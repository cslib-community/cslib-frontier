/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Evasiveness
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicial link-persistence switching bounds and `wedgeJoinSkeleton`

This module lifts topological non-collapsibility of induced links to multi-stage Håstad switching
lower bounds for unbounded-fan-in `AC⁰` circuits [Hastad1986], [Jukna2012], and instantiates the
bound on the asymmetric, zero-Euler-characteristic simplicial join family
`wedgeJoinSkeleton m r = wedgeCircleSphereComplex * Skel_r(Fin m)`.

## Main definitions

* `Cslib.Combinatorics.AbstractSimplicialComplex.HasLinkPersistenceCount`: purely combinatorial
  count of restriction pairs retaining a non-Whitehead-collapsible induced link.
* `Cslib.Combinatorics.AbstractSimplicialComplex.leftProjection`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.rightProjection`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton`: coordinate projections onto the
  left `6`-vertex and right `m`-vertex blocks, and the asymmetric simplicial join
  `wedgeCircleSphereComplex * Skel_r(Fin m)` (`χ̃ = 0`) whose cardinality-`r` right-block induced
  links recover `wedgeCircleSphereComplex` and hence have `β̃₁ = 1`.

## Main results

* `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_of_hasLinkPersistenceCount`:
  multi-stage Håstad switching `AC⁰` circuit size lower bound from combinatorial link-persistence.
* `Cslib.Combinatorics.AbstractSimplicialComplex.exists_depth_le_two_circuit_outsideIndicator`:
  every `Δ.outsideIndicator` is computed by a depth-`≤ 2` `Unbounded.signature` circuit (monotone
  DNF over non-faces).
* `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton_reducedEulerChar`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton_fourierCoeff_univ`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton_outsideIndicator_not_symmetric`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton_hasLinkPersistenceCount`:
  zero reduced Euler characteristic, vanishing top Fourier coefficient, asymmetry, and exact
  link-persistence count for `wedgeJoinSkeleton`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_wedgeJoinSkeleton`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_wedgeJoinSkeleton_half`:
  exponential `AC⁰` lower bounds on both the `(m, s, d)`-tuned threshold and the fixed
  `(s, d)`-independent family `wedgeJoinSkeleton m (m / 2)` (`d ≥ 1`).

## Implementation notes

* The coordinate projections `leftProjection` and `rightProjection` are equipped with reusable
  membership, union, and embedding-composition normal-form lemmas (`mem_leftProjection`,
  `leftProjection_union`, `leftProjection_map_castAddEmb`, etc.), keeping face-counting and
  induced-link identification proofs concise.
* `linkInduced_wedgeJoinSkeleton_eq_map` isolates the topological identification of cardinality-`r`
  right-block induced links with `wedgeCircleSphereComplex`, separating it cleanly from the
  combinatorial count in `wedgeJoinSkeleton_hasLinkPersistenceCount`.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Combinatorics.AbstractSimplicialComplex

open Finset

/-! ### Simplicial link-persistence to multi-stage Håstad `AC⁰` lower bounds -/

/-- Purely combinatorial link-persistence count: there exists a family of at least `M` disjoint
pairs `(T, F)` of subsets of `Fin n` with `|(T ∪ F)ᶜ| = ℓ` such that `T ∈ Δ.faces` and some
`W ⊆ (T ∪ F)ᶜ` of size at least `s` has non-Whitehead-collapsible induced link
`Δ.linkInduced T W hT`. -/
def HasLinkPersistenceCount {n : ℕ} (Δ : AbstractSimplicialComplex (Fin n))
    (ℓ s M : ℕ) : Prop :=
  ∃ S : Finset (Finset (Fin n) × Finset (Fin n)),
    M ≤ S.card ∧ ∀ T F, (T, F) ∈ S →
      Disjoint T F ∧ (T ∪ F)ᶜ.card = ℓ ∧
      ∃ (hT : T ∈ Δ.faces) (W : Finset (Fin n)),
        W ⊆ (T ∪ F)ᶜ ∧ s ≤ W.card ∧ ¬ (Δ.linkInduced T W hT).WhiteheadCollapsible

private def restrictTreeToSubtype {ι' : Type*} [DecidableEq ι'] (W : Finset ι') :
    Cslib.DecisionTree ι' Bool → Cslib.DecisionTree {i : ι' // i ∈ W} Bool
  | .leaf c => .leaf c
  | .node i t₀ t₁ =>
    if h : i ∈ W then
      .node ⟨i, h⟩ (restrictTreeToSubtype W t₀) (restrictTreeToSubtype W t₁)
    else
      restrictTreeToSubtype W t₀

private def extendFromSubtype {ι' : Type*} [DecidableEq ι'] (W : Finset ι')
    (y : {i : ι' // i ∈ W} → Bool) (i : ι') : Bool :=
  if h : i ∈ W then y ⟨i, h⟩ else false

private theorem eval_restrictTreeToSubtype {ι' : Type*} [DecidableEq ι'] (W : Finset ι')
    (t : Cslib.DecisionTree ι' Bool) (y : {i : ι' // i ∈ W} → Bool) :
    (restrictTreeToSubtype W t).eval y = t.eval (extendFromSubtype W y) := by
  induction t with
  | leaf c => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeToSubtype
    split_ifs with h
    · simp only [Cslib.DecisionTree.eval_node, extendFromSubtype, h, ↓reduceDIte]
      cases y ⟨i, h⟩ <;> simp [ih₀, ih₁]
    · simp [extendFromSubtype, h, ih₀]

private theorem depth_restrictTreeToSubtype_le {ι' : Type*} [DecidableEq ι'] (W : Finset ι')
    (t : Cslib.DecisionTree ι' Bool) :
    (restrictTreeToSubtype W t).depth ≤ t.depth := by
  induction t with
  | leaf c => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeToSubtype
    split_ifs with h <;> simp only [Cslib.DecisionTree.depth_node] <;> omega

private theorem card_le_complexity_fill_of_not_whiteheadCollapsible_linkInduced
    {n : ℕ} {Δ : AbstractSimplicialComplex (Fin n)} {T W : Finset (Fin n)}
    (hTW : Disjoint T W) (hT : T ∈ Δ.faces) (hWne : W.Nonempty)
    (hnc : ¬ (Δ.linkInduced T W hT).WhiteheadCollapsible)
    {ρ : BitString.PartialAssignment (Fin n)}
    (hρ_true : ∀ i, ρ i = some true ↔ i ∈ T)
    (hρW : ∀ i ∈ W, ρ i = none) :
    W.card ≤ Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ.fill x)) := by
  have _ : Nonempty {i : Fin n // i ∈ W} := ⟨⟨hWne.choose, hWne.choose_spec⟩⟩
  -- Extend `ρ` to `ρ'` fixing all free coordinates outside `W` to `false`.
  let ρ' : BitString.PartialAssignment (Fin n) := fun i =>
    if i ∈ W then none else match ρ i with
      | some b => some b
      | none => some false
  have hExt : ρ'.Extends ρ := by
    intro i b hi
    have hiW : i ∉ W := fun hw => by simp [hρW i hw] at hi
    simp [ρ', hiW, hi]
  -- Further restriction only lowers decision-tree complexity.
  have hstep1 : Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ'.fill x)) ≤
      Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ.fill x)) := by
    have hcomp := Cslib.DecisionTree.complexity_comp_fill_le ρ'
      (fun y => Δ.outsideIndicator (ρ.fill y))
    have hfun : ((fun y => Δ.outsideIndicator (ρ.fill y)) ∘ ρ'.fill) =
        fun x => Δ.outsideIndicator (ρ'.fill x) :=
      funext fun x =>
        congrArg Δ.outsideIndicator (BitString.PartialAssignment.fill_fill_of_extends hExt x)
    rwa [hfun] at hcomp
  -- Relate `Δ.outsideIndicator ∘ ρ'.fill` on `extendFromSubtype W y` to `linkInduced`.
  have hlink_eq (y : {i : Fin n // i ∈ W} → Bool) :
      Δ.outsideIndicator (ρ'.fill (extendFromSubtype W y)) =
        (Δ.linkInduced T W hT).outsideIndicator y := by
    unfold outsideIndicator
    have hsupp : BitString.supportEquiv (ρ'.fill (extendFromSubtype W y)) =
        T ∪ (BitString.supportEquiv y).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      unfold BitString.PartialAssignment.fill extendFromSubtype
      simp only [ρ', BitString.mem_supportEquiv, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      by_cases hiW : i ∈ W
      · have hiT : i ∉ T := Finset.disjoint_right.1 hTW hiW
        simp only [hiW, ↓reduceIte, ↓reduceDIte, Option.getD_none, hiT, false_or]
        exact ⟨fun hy => ⟨⟨i, hiW⟩, hy, rfl⟩,
          fun ⟨u, hu, huv⟩ => (Subtype.ext huv : u = ⟨i, hiW⟩) ▸ hu⟩
      · simp only [hiW, ↓reduceIte]
        by_cases hiT : i ∈ T
        · rw [(hρ_true i).2 hiT]
          simp [hiT]
        · simp only [hiT, false_or]
          constructor
          · intro h
            cases hρi : ρ i with
            | none =>
              rw [hρi] at h
              exact absurd h Bool.false_ne_true
            | some b =>
              cases b
              · rw [hρi] at h
                exact absurd h Bool.false_ne_true
              · exact absurd ((hρ_true i).1 hρi) hiT
          · rintro ⟨u, _, rfl⟩
            exact absurd u.property hiW
    rw [hsupp]
    simp only [mem_linkInduced_faces]
  -- Any tree for `Δ.outsideIndicator ∘ ρ'.fill` restricts to `(Δ.linkInduced T W hT)`.
  have hstep2 : Cslib.DecisionTree.complexity (Δ.linkInduced T W hT).outsideIndicator ≤
      Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ'.fill x)) := by
    obtain ⟨t, ht, hd⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity
      (fun x => Δ.outsideIndicator (ρ'.fill x))
    refine (Cslib.DecisionTree.complexity_le_depth (t := restrictTreeToSubtype W t) ?_).trans
      ((depth_restrictTreeToSubtype_le W t).trans hd.le)
    intro y
    rw [eval_restrictTreeToSubtype, ht]
    exact hlink_eq y
  have hev : Cslib.DecisionTree.complexity (Δ.linkInduced T W hT).outsideIndicator = W.card := by
    have h := decisionTree_complexity_eq_card_of_not_whiteheadCollapsible hnc
    rwa [Fintype.card_coe] at h
  omega

/-- Partial assignment encoding a disjoint pair `(T, F)`: `true` on `T`, `false` on `F`, and free
elsewhere. -/
private def pairToPartialAssignment {n : ℕ} (T F : Finset (Fin n)) :
    BitString.PartialAssignment (Fin n) :=
  fun i => if i ∈ T then some true else if i ∈ F then some false else none

private theorem pairToPartialAssignment_free {n : ℕ} {T F : Finset (Fin n)} :
    (pairToPartialAssignment T F).free = (T ∪ F)ᶜ := by
  ext i
  by_cases hiT : i ∈ T <;> by_cases hiF : i ∈ F <;>
    simp [BitString.PartialAssignment.mem_free, pairToPartialAssignment, hiT, hiF]

private theorem pairToPartialAssignment_true_iff {n : ℕ} {T F : Finset (Fin n)} (i : Fin n) :
    pairToPartialAssignment T F i = some true ↔ i ∈ T := by
  unfold pairToPartialAssignment
  by_cases hiT : i ∈ T <;> by_cases hiF : i ∈ F <;> simp [hiT, hiF]

private theorem pairToPartialAssignment_false_iff {n : ℕ} {T F : Finset (Fin n)}
    (hTF : Disjoint T F) (i : Fin n) :
    pairToPartialAssignment T F i = some false ↔ i ∈ F := by
  unfold pairToPartialAssignment
  by_cases hiT : i ∈ T
  · have hiF : i ∉ F := Finset.disjoint_left.1 hTF hiT
    simp [hiT, hiF]
  · by_cases hiF : i ∈ F <;> simp [hiT, hiF]

/-- Multi-stage Håstad switching lower bound from purely combinatorial simplicial
link-persistence. -/
theorem ac0_size_lower_bound_of_hasLinkPersistenceCount {n s d M : ℕ}
    {Δ : AbstractSimplicialComplex (Fin n)}
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single Δ.outsideIndicator))
    (hd : C.depth ≤ d) (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ d ≤ n)
    (hpers : HasLinkPersistenceCount Δ (n / (16 * s + 1) ^ d) s M) :
    2 ^ s * M ≤ C.size *
      (n.choose (n / (16 * s + 1) ^ d) * 2 ^ (n - n / (16 * s + 1) ^ d)) := by
  set ℓ := n / (16 * s + 1) ^ d
  obtain ⟨S, hMS, hS⟩ := hpers
  let Bad := (BitString.PartialAssignment.withFree (Fin n) ℓ).filter fun ρ =>
    ∃ k, C.program.depths k ≤ d ∧
      ¬ Cslib.Circuits.Boolean.Shallow s ρ
        fun x => C.program.eval Cslib.Circuits.Boolean.Unbounded.interpretation x k
  -- Inject `S` into `Bad` via `(T, F) ↦ pairToPartialAssignment T F`.
  have hM_le_Bad : S.card ≤ Bad.card := by
    refine Finset.card_le_card_of_injOn (fun p => pairToPartialAssignment p.1 p.2) ?_ ?_
    · intro p hp
      obtain ⟨hTF, hcompl, hT, W, hWsub, hsW, hnc⟩ := hS p.1 p.2 hp
      let ρ := pairToPartialAssignment p.1 p.2
      have hfree : ρ.free = (p.1 ∪ p.2)ᶜ := pairToPartialAssignment_free
      have hρ_withFree : ρ ∈ BitString.PartialAssignment.withFree (Fin n) ℓ :=
        BitString.PartialAssignment.mem_withFree.2 (hfree ▸ hcompl)
      have hTW : Disjoint p.1 W :=
        Finset.disjoint_of_subset_right hWsub
          (Finset.disjoint_of_subset_left Finset.subset_union_left disjoint_compl_right)
      have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
      have hρW : ∀ i ∈ W, ρ i = none := fun i hi =>
        BitString.PartialAssignment.mem_free.1 (hfree ▸ hWsub hi)
      have hdeep_out : ¬ Cslib.Circuits.Boolean.Shallow s ρ Δ.outsideIndicator := by
        intro hsh
        have hcomp := card_le_complexity_fill_of_not_whiteheadCollapsible_linkInduced
          hTW hT hWne hnc (pairToPartialAssignment_true_iff (T := p.1) (F := p.2)) hρW
        change Cslib.DecisionTree.complexity
          (fun x => Δ.outsideIndicator ((pairToPartialAssignment p.1 p.2).fill x)) < s at hsh
        omega
      have hout_eq : (fun x => C.program.trace
          Cslib.Circuits.Boolean.Unbounded.interpretation x (C.outputs 0)) =
          Δ.outsideIndicator :=
        funext fun x => congrFun (hC x) 0
      have hex : ∃ k, C.program.depths k ≤ d ∧
          ¬ Cslib.Circuits.Boolean.Shallow s ρ
            fun x => C.program.eval Cslib.Circuits.Boolean.Unbounded.interpretation x k := by
        by_contra hall
        push Not at hall
        have hsh := Cslib.Circuits.Boolean.Unbounded.shallow_output (C := C) hs
          (fun k hk => hall k (hk.trans hd))
        rw [hout_eq] at hsh
        exact hdeep_out hsh
      exact Finset.mem_filter.2 ⟨hρ_withFree, hex⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hTF₁ := (hS p₁.1 p₁.2 hp₁).1
      have hTF₂ := (hS p₂.1 p₂.2 hp₂).1
      have h1 : p₁.1 = p₂.1 := by
        ext i
        rw [← pairToPartialAssignment_true_iff (F := p₁.2),
          ← pairToPartialAssignment_true_iff (F := p₂.2), heq]
      have h2 : p₁.2 = p₂.2 := by
        ext i
        rw [← pairToPartialAssignment_false_iff hTF₁,
          ← pairToPartialAssignment_false_iff hTF₂, heq]
      exact Prod.ext h1 h2
  -- Apply multi-stage Håstad switching and compare the bad restriction count with `M`.
  have hsw := Cslib.Circuits.Boolean.Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
    (p := C.program) hs hn d le_rfl
  have hG : (#{k : Fin C.size | C.program.depths k ≤ d}) ≤ C.size := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin C.size))
      (fun k => C.program.depths k ≤ d)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hWcard : #(BitString.PartialAssignment.withFree (Fin n) ℓ) =
      n.choose ℓ * 2 ^ (n - ℓ) := by
    rw [BitString.PartialAssignment.card_withFree, Fintype.card_fin]
  calc 2 ^ s * M
      ≤ 2 ^ s * S.card := Nat.mul_le_mul_left _ hMS
    _ ≤ 2 ^ s * Bad.card := Nat.mul_le_mul_left _ hM_le_Bad
    _ ≤ (#{k : Fin C.size | C.program.depths k ≤ d}) *
          #(BitString.PartialAssignment.withFree (Fin n) ℓ) := hsw
    _ ≤ C.size * (n.choose ℓ * 2 ^ (n - ℓ)) := by
        rw [hWcard]
        exact Nat.mul_le_mul_right _ hG

/-- Every simplicial complex outside indicator `Δ.outsideIndicator` is computed by a depth-`≤ 2`
`Unbounded.signature` circuit (built as a monotone DNF: disjunction over non-faces of conjunctions
of their vertex coordinates). -/
theorem exists_depth_le_two_circuit_outsideIndicator {n : ℕ}
    (Δ : AbstractSimplicialComplex (Fin n)) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single Δ.outsideIndicator) ∧ C.depth ≤ 2 := by
  let nonFaces : List (Finset (Fin n)) :=
    (Finset.univ.powerset.filter fun σ => σ ∉ Δ.faces).toList
  let term (σ : Finset (Fin n)) :
      Cslib.Circuits.Formula Cslib.Circuits.Boolean.Unbounded.signature n :=
    .gate (.and σ.toList.length) fun j => .input (σ.toList.get j)
  let F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.Unbounded.signature n :=
    .gate (.or nonFaces.length) fun k => term (nonFaces.get k)
  refine ⟨F.toCircuit, Cslib.Circuits.Formula.Computes.toCircuit ?_, ?_⟩
  · intro x
    rw [Bool.eq_iff_iff]
    have hterm (σ : Finset (Fin n)) :
        (term σ).eval Cslib.Circuits.Boolean.Unbounded.interpretation x = true ↔
          ∀ i ∈ σ, x i = true := by
      dsimp only [term]
      rw [Cslib.Circuits.Formula.eval_gate]
      simp only [Cslib.Circuits.Boolean.Unbounded.interpretation_and,
        Cslib.Circuits.Formula.eval_input, decide_eq_true_eq]
      constructor
      · intro h i hi
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hi)
        exact h j
      · intro h j
        exact h _ (Finset.mem_toList.1 (List.get_mem _ j))
    have hF : F.eval Cslib.Circuits.Boolean.Unbounded.interpretation x = true ↔
        ∃ σ, σ ∉ Δ.faces ∧ ∀ i ∈ σ, x i = true := by
      dsimp only [F]
      rw [Cslib.Circuits.Formula.eval_gate]
      simp only [Cslib.Circuits.Boolean.Unbounded.interpretation_or, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk⟩
        have hmem := Finset.mem_toList.1 (List.get_mem nonFaces k)
        exact ⟨nonFaces.get k, (Finset.mem_filter.1 hmem).2, (hterm _).1 hk⟩
      · rintro ⟨σ, hσnot, hσx⟩
        have hmem : σ ∈ nonFaces := Finset.mem_toList.2 <|
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ σ), hσnot⟩
        obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hmem
        exact ⟨k, (hterm _).2 hσx⟩
    rw [hF]
    unfold outsideIndicator
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨σ, hσnot, hσx⟩ hsupp
      have hsub : σ ⊆ BitString.supportEquiv x := fun i hi =>
        (BitString.mem_supportEquiv x i).2 (hσx i hi)
      exact hσnot (Δ.down_closed hsupp hsub)
    · intro hnot
      exact ⟨BitString.supportEquiv x, hnot, fun i hi => (BitString.mem_supportEquiv x i).1 hi⟩
  · refine (Cslib.Circuits.Formula.depth_toCircuit_le F).trans ?_
    have hterm_le (σ : Finset (Fin n)) : (term σ).depth ≤ 1 := by
      rw [Cslib.Circuits.Formula.depth_gate]
      exact Nat.add_le_add_right (Finset.sup_le fun _ _ => le_rfl) 1
    rw [Cslib.Circuits.Formula.depth_gate]
    exact Nat.add_le_add_right (Finset.sup_le fun k _ => hterm_le (nonFaces.get k)) 1

/-! ### Asymmetric zero-Euler-characteristic instantiation `wedgeJoinSkeleton` -/

/-- Projection of the first `6` coordinates of a face in `Fin (6 + m)`. -/
def leftProjection {m : ℕ} (σ : Finset (Fin (6 + m))) : Finset (Fin 6) :=
  Finset.univ.filter fun i : Fin 6 => Fin.castAdd m i ∈ σ

/-- Projection of the last `m` coordinates of a face in `Fin (6 + m)`. -/
def rightProjection {m : ℕ} (σ : Finset (Fin (6 + m))) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => Fin.natAdd 6 j ∈ σ

section Projections

variable {m : ℕ}

private theorem mem_leftProjection {σ : Finset (Fin (6 + m))} {i : Fin 6} :
    i ∈ leftProjection σ ↔ Fin.castAdd m i ∈ σ := by
  simp [leftProjection]

private theorem mem_rightProjection {σ : Finset (Fin (6 + m))} {j : Fin m} :
    j ∈ rightProjection σ ↔ Fin.natAdd 6 j ∈ σ := by
  simp [rightProjection]

private theorem leftProjection_empty : leftProjection (m := m) ∅ = ∅ := by
  ext i
  simp [mem_leftProjection]

private theorem rightProjection_empty : rightProjection (m := m) ∅ = ∅ := by
  ext j
  simp [mem_rightProjection]

private theorem leftProjection_mono {σ τ : Finset (Fin (6 + m))} (h : σ ⊆ τ) :
    leftProjection σ ⊆ leftProjection τ := fun _ hi =>
  mem_leftProjection.2 (h (mem_leftProjection.1 hi))

private theorem rightProjection_mono {σ τ : Finset (Fin (6 + m))} (h : σ ⊆ τ) :
    rightProjection σ ⊆ rightProjection τ := fun _ hj =>
  mem_rightProjection.2 (h (mem_rightProjection.1 hj))

private theorem leftProjection_union (σ τ : Finset (Fin (6 + m))) :
    leftProjection (σ ∪ τ) = leftProjection σ ∪ leftProjection τ := by
  ext i
  simp [mem_leftProjection]

private theorem rightProjection_union (σ τ : Finset (Fin (6 + m))) :
    rightProjection (σ ∪ τ) = rightProjection σ ∪ rightProjection τ := by
  ext j
  simp [mem_rightProjection]

private theorem leftProjection_map_castAddEmb (A : Finset (Fin 6)) :
    leftProjection (A.map (Fin.castAddEmb m)) = A := by
  ext i
  simp only [mem_leftProjection, Finset.mem_map, Fin.castAddEmb_apply]
  exact ⟨fun ⟨_, hu, h⟩ => Fin.castAdd_injective 6 m h ▸ hu, fun hi => ⟨i, hi, rfl⟩⟩

private theorem rightProjection_map_castAddEmb (A : Finset (Fin 6)) :
    rightProjection (A.map (Fin.castAddEmb m)) = ∅ := by
  ext j
  simp only [mem_rightProjection, Finset.mem_map, Fin.castAddEmb_apply,
    Finset.notMem_empty, iff_false]
  rintro ⟨_, _, h⟩
  fin_index

private theorem leftProjection_map_natAddEmb (B : Finset (Fin m)) :
    leftProjection (B.map (Fin.natAddEmb 6)) = ∅ := by
  ext i
  simp only [mem_leftProjection, Finset.mem_map, Fin.natAddEmb_apply,
    Finset.notMem_empty, iff_false]
  rintro ⟨_, _, h⟩
  fin_index

private theorem rightProjection_map_natAddEmb (B : Finset (Fin m)) :
    rightProjection (B.map (Fin.natAddEmb 6)) = B := by
  ext j
  simp only [mem_rightProjection, Finset.mem_map, Fin.natAddEmb_apply]
  exact ⟨fun ⟨_, hj, h⟩ => Fin.natAdd_injective m 6 h ▸ hj, fun hj => ⟨j, hj, rfl⟩⟩

private theorem disjoint_map_castAddEmb_natAddEmb (A : Finset (Fin 6)) (B : Finset (Fin m)) :
    Disjoint (A.map (Fin.castAddEmb m)) (B.map (Fin.natAddEmb 6)) := by
  refine Finset.disjoint_left.2 fun _ hxA hxB => ?_
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 hxA
  obtain ⟨_, _, _⟩ := Finset.mem_map.1 hxB
  fin_index [Fin.castAddEmb_apply, Fin.natAddEmb_apply]

private theorem map_projections_union (σ : Finset (Fin (6 + m))) :
    (leftProjection σ).map (Fin.castAddEmb m) ∪
      (rightProjection σ).map (Fin.natAddEmb 6) = σ := by
  ext x
  simp only [mem_union, mem_map, mem_leftProjection, mem_rightProjection, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro (⟨_, hi, rfl⟩ | ⟨_, hj, rfl⟩) <;> assumption
  · intro hx
    by_cases h6 : x.val < 6
    · refine Or.inl ⟨⟨x.val, h6⟩, ?_, Fin.ext rfl⟩
      have heq : Fin.castAdd m ⟨x.val, h6⟩ = x := Fin.ext rfl
      rwa [heq]
    · refine Or.inr ⟨⟨x.val - 6, by omega⟩, ?_, by fin_index⟩
      have heq : Fin.natAdd 6 ⟨x.val - 6, by omega⟩ = x := by fin_index
      rwa [heq]

end Projections

/-- Simplicial join `wedgeCircleSphereComplex * Skel_r(Fin m)` on `6 + m` vertices: a face
restricts to a face of `wedgeCircleSphereComplex` on the first `6` vertices and has at most `r`
vertices among the remaining `m` coordinates. -/
def wedgeJoinSkeleton (m r : ℕ) : AbstractSimplicialComplex (Fin (6 + m)) where
  faces := Finset.univ.powerset.filter fun σ =>
    leftProjection σ ∈ wedgeCircleSphereComplex.faces ∧ (rightProjection σ).card ≤ r
  empty_mem := by
    simp [leftProjection_empty, rightProjection_empty, wedgeCircleSphereComplex.empty_mem]
  down_closed := fun {σ τ} hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    exact ⟨wedgeCircleSphereComplex.down_closed hτ.1 (leftProjection_mono hστ),
      (Finset.card_le_card (rightProjection_mono hστ)).trans hτ.2⟩

private theorem mem_wedgeJoinSkeleton_faces {m r : ℕ} {σ : Finset (Fin (6 + m))} :
    σ ∈ (wedgeJoinSkeleton m r).faces ↔
      leftProjection σ ∈ wedgeCircleSphereComplex.faces ∧ (rightProjection σ).card ≤ r := by
  simp only [wedgeJoinSkeleton, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and]

/-- Every `wedgeJoinSkeleton m r` has reduced Euler characteristic `0`. -/
theorem wedgeJoinSkeleton_reducedEulerChar (m r : ℕ) :
    (wedgeJoinSkeleton m r).reducedEulerChar = 0 := by
  let skel : Finset (Finset (Fin m)) := Finset.univ.powerset.filter fun B => B.card ≤ r
  let combine : Finset (Fin 6) × Finset (Fin m) → Finset (Fin (6 + m)) := fun p =>
    p.1.map (Fin.castAddEmb m) ∪ p.2.map (Fin.natAddEmb 6)
  have hleft_comb (A : Finset (Fin 6)) (B : Finset (Fin m)) :
      leftProjection (combine (A, B)) = A := by
    simp [combine, leftProjection_union, leftProjection_map_castAddEmb,
      leftProjection_map_natAddEmb]
  have hright_comb (A : Finset (Fin 6)) (B : Finset (Fin m)) :
      rightProjection (combine (A, B)) = B := by
    simp [combine, rightProjection_union, rightProjection_map_castAddEmb,
      rightProjection_map_natAddEmb]
  -- Biject faces of `wedgeJoinSkeleton m r` with pairs in `wedgeCircleSphereComplex × skel`.
  unfold reducedEulerChar
  have hbij : ∑ σ ∈ (wedgeJoinSkeleton m r).faces, (-1 : ℤ) ^ σ.card =
      ∑ p ∈ wedgeCircleSphereComplex.faces ×ˢ skel,
        (-1 : ℤ) ^ (p.1.card + p.2.card) := by
    refine Finset.sum_nbij' (fun σ => (leftProjection σ, rightProjection σ)) combine
      (fun σ hσ => ?_) (fun p hp => ?_) (fun σ _ => map_projections_union σ)
      (fun p _ => Prod.ext (hleft_comb p.1 p.2) (hright_comb p.1 p.2)) (fun σ _ => ?_)
    · obtain ⟨hL, hR⟩ := mem_wedgeJoinSkeleton_faces.1 hσ
      exact Finset.mem_product.2 ⟨hL, Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hR⟩⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      rw [mem_wedgeJoinSkeleton_faces, hleft_comb, hright_comb]
      exact ⟨h1, (Finset.mem_filter.1 h2).2⟩
    · have hcard : σ.card = (leftProjection σ).card + (rightProjection σ).card := by
        conv_lhs => rw [← map_projections_union σ]
        rw [Finset.card_union_of_disjoint (disjoint_map_castAddEmb_natAddEmb _ _),
          Finset.card_map, Finset.card_map]
      rw [hcard]
  rw [hbij, Finset.sum_product]
  have hfact : ∑ A ∈ wedgeCircleSphereComplex.faces, ∑ B ∈ skel, (-1 : ℤ) ^ (A.card + B.card) =
      wedgeCircleSphereComplex.reducedEulerChar * ∑ B ∈ skel, (-1 : ℤ) ^ B.card := by
    unfold reducedEulerChar
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => pow_add (-1 : ℤ) A.card B.card
  rw [hfact, wedgeCircleSphereComplex_reducedEulerChar, zero_mul]

/-- The top Fourier coefficient of `(wedgeJoinSkeleton m r).outsideIndicator` vanishes
identically for all `m, r`. -/
theorem wedgeJoinSkeleton_fourierCoeff_univ (m r : ℕ) :
    BitString.fourierCoeff
      (fun x => BitString.signVal ((wedgeJoinSkeleton m r).outsideIndicator x)) Finset.univ = 0 :=
  fourierCoeff_univ_outsideIndicator_eq_zero_of_reducedEulerChar_eq_zero
    (wedgeJoinSkeleton_reducedEulerChar m r)

/-- `(wedgeJoinSkeleton m r).outsideIndicator` is asymmetric: it takes different values on two
inputs of equal Hamming weight `3` (`{0, 1, 2}` vs. `{0, 3, 4}`). -/
theorem wedgeJoinSkeleton_outsideIndicator_not_symmetric (m r : ℕ) :
    (BitString.supportEquiv (fun i : Fin (6 + m) => decide (i.val ∈ ({0, 1, 2} : Finset ℕ)))).card =
      (BitString.supportEquiv
        (fun i : Fin (6 + m) => decide (i.val ∈ ({0, 3, 4} : Finset ℕ)))).card ∧
      (wedgeJoinSkeleton m r).outsideIndicator
          (fun i : Fin (6 + m) => decide (i.val ∈ ({0, 1, 2} : Finset ℕ))) ≠
        (wedgeJoinSkeleton m r).outsideIndicator
          (fun i : Fin (6 + m) => decide (i.val ∈ ({0, 3, 4} : Finset ℕ))) := by
  have hsupp (a b c : Fin 6) :
      BitString.supportEquiv
          (fun i : Fin (6 + m) => decide (i.val ∈ ({a.val, b.val, c.val} : Finset ℕ))) =
        ({a, b, c} : Finset (Fin 6)).map (Fin.castAddEmb m) := by
    ext i
    rw [BitString.mem_supportEquiv, decide_eq_true_eq]
    simp only [mem_insert, mem_singleton, mem_map, Fin.castAddEmb_apply]
    constructor
    · rintro (h | h | h)
      · exact ⟨a, Or.inl rfl, Fin.ext h.symm⟩
      · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext h.symm⟩
      · exact ⟨c, Or.inr (Or.inr rfl), Fin.ext h.symm⟩
    · rintro ⟨_, rfl | rfl | rfl, rfl⟩ <;> simp
  have hx_supp : BitString.supportEquiv
      (fun i : Fin (6 + m) => decide (i.val ∈ ({0, 1, 2} : Finset ℕ))) =
      ({0, 1, 2} : Finset (Fin 6)).map (Fin.castAddEmb m) := hsupp 0 1 2
  have hy_supp : BitString.supportEquiv
      (fun i : Fin (6 + m) => decide (i.val ∈ ({0, 3, 4} : Finset ℕ))) =
      ({0, 3, 4} : Finset (Fin 6)).map (Fin.castAddEmb m) := hsupp 0 3 4
  refine ⟨?_, ?_⟩
  · rw [hx_supp, hy_supp, Finset.card_map, Finset.card_map]
    decide
  · unfold outsideIndicator
    rw [hx_supp, hy_supp]
    have hx_not : ({0, 1, 2} : Finset (Fin 6)).map (Fin.castAddEmb m) ∉
        (wedgeJoinSkeleton m r).faces := by
      intro hmem
      obtain ⟨hL, _⟩ := mem_wedgeJoinSkeleton_faces.1 hmem
      rw [leftProjection_map_castAddEmb] at hL
      exact absurd hL (by decide)
    have hy_in : ({0, 3, 4} : Finset (Fin 6)).map (Fin.castAddEmb m) ∈
        (wedgeJoinSkeleton m r).faces := by
      rw [mem_wedgeJoinSkeleton_faces, leftProjection_map_castAddEmb,
        rightProjection_map_castAddEmb, Finset.card_empty]
      exact ⟨by decide, Nat.zero_le r⟩
    rw [decide_eq_true hx_not, decide_eq_false (not_not.2 hy_in)]
    decide

/-- Any cardinality-`r` right-block face `T = A.map (Fin.natAddEmb 6)` induces a link on any
vertex set `W` disjoint from `T` containing the left `6`-vertex block that is isomorphic to
`wedgeCircleSphereComplex`. -/
private theorem linkInduced_wedgeJoinSkeleton_eq_map {m r : ℕ}
    {A : Finset (Fin m)} (hAcard : A.card = r)
    {W : Finset (Fin (6 + m))} (hWT : Disjoint W (A.map (Fin.natAddEmb 6)))
    (hcast : ∀ i : Fin 6, Fin.castAdd m i ∈ W)
    (hTmem : A.map (Fin.natAddEmb 6) ∈ (wedgeJoinSkeleton m r).faces) :
    (wedgeJoinSkeleton m r).linkInduced (A.map (Fin.natAddEmb 6)) W hTmem =
      wedgeCircleSphereComplex.map
        { toFun := fun i => ⟨Fin.castAdd m i, hcast i⟩
          inj' := fun _ _ h => Fin.castAdd_injective 6 m (congrArg Subtype.val h) } := by
  let T := A.map (Fin.natAddEmb 6)
  let embW : Fin 6 ↪ {x : Fin (6 + m) // x ∈ W} :=
    { toFun := fun i => ⟨Fin.castAdd m i, hcast i⟩
      inj' := fun _ _ h => Fin.castAdd_injective 6 m (congrArg Subtype.val h) }
  apply AbstractSimplicialComplex.ext
  ext B
  simp only [mem_linkInduced_faces, mem_wedgeJoinSkeleton_faces, mem_map_faces]
  constructor
  · rintro ⟨hL, hR⟩
    -- Since `T` already fills the `r`-vertex right-block quota, `B` lies in the left `6` vertices.
    have hB_left : ∀ x ∈ B, x.val.val < 6 := by
      intro x hxB
      by_contra hge
      have hxnotT : x.val ∉ T := Finset.disjoint_left.1 hWT x.property
      let j₀ : Fin m := ⟨x.val.val - 6, by omega⟩
      have hj₀eq : Fin.natAdd 6 j₀ = x.val := by fin_index [j₀]
      have hj₀_notA : j₀ ∉ A := fun hj₀A =>
        hxnotT (Finset.mem_map.2 ⟨j₀, hj₀A, hj₀eq⟩)
      have hAsubR : insert j₀ A ⊆ rightProjection
          (T ∪ B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        intro j hj
        rw [rightProjection_union, rightProjection_map_natAddEmb]
        rcases Finset.mem_insert.1 hj with rfl | hjA
        · refine Finset.mem_union_right _ (mem_rightProjection.2 ?_)
          exact Finset.mem_map.2 ⟨x, hxB, hj₀eq.symm⟩
        · exact Finset.mem_union_left _ hjA
      finset_card
    let B₀ := leftProjection (T ∪ B.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hB₀ : B₀ = leftProjection (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      simp [B₀, T, leftProjection_union, leftProjection_map_natAddEmb]
    refine ⟨B₀, hL, ?_⟩
    ext x
    simp only [hB₀, mem_map, mem_leftProjection, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, ⟨y, hyB, hyi⟩, rfl⟩
      have hyx : y = embW i := Subtype.ext hyi
      exact hyx ▸ hyB
    · intro hxB
      let i : Fin 6 := ⟨x.val.val, hB_left x hxB⟩
      have hix : Fin.castAdd m i = x.val := Fin.ext rfl
      exact ⟨i, ⟨x, hxB, hix.symm⟩, Subtype.ext hix⟩
  · rintro ⟨B₀, hB₀, rfl⟩
    have hcomp : (B₀.map embW).map ⟨Subtype.val, Subtype.val_injective⟩ =
        B₀.map (Fin.castAddEmb m) := by
      rw [Finset.map_map]
      rfl
    rw [hcomp, leftProjection_union, leftProjection_map_natAddEmb, leftProjection_map_castAddEmb,
      Finset.empty_union, rightProjection_union, rightProjection_map_natAddEmb,
      rightProjection_map_castAddEmb, Finset.union_empty, hAcard]
    exact ⟨hB₀, le_rfl⟩

/-- Link-persistence count for `wedgeJoinSkeleton m r`: every restriction leaving all `6` vertices
of `wedgeCircleSphereComplex` free and fixing exactly `r` of the remaining `6 + m - ℓ` fixed
vertices to `true` yields an induced link with `β̃₁ = 1`. -/
theorem wedgeJoinSkeleton_hasLinkPersistenceCount {m r ℓ s : ℕ}
    (hs : 6 ≤ s) (hsℓ : s ≤ ℓ) (hℓ : ℓ ≤ 6 + m) :
    HasLinkPersistenceCount (wedgeJoinSkeleton m r) ℓ s
      (m.choose (ℓ - 6) * (6 + m - ℓ).choose r) := by
  set Δ := wedgeJoinSkeleton m r
  -- Choose `U ⊆ Fin m` of size `6 + m - ℓ` (fixed right-block coordinates) and `A ⊆ U` of size `r`.
  let fixedSets : Finset (Finset (Fin m)) := Finset.univ.powersetCard (6 + m - ℓ)
  let pairsSig : Finset ((U : Finset (Fin m)) × Finset (Fin m)) :=
    fixedSets.sigma fun U => U.powersetCard r
  let toPair : ((U : Finset (Fin m)) × Finset (Fin m)) →
      Finset (Fin (6 + m)) × Finset (Fin (6 + m)) := fun p =>
    (p.2.map (Fin.natAddEmb 6), (p.1 \ p.2).map (Fin.natAddEmb 6))
  have hinj : Set.InjOn toPair (pairsSig : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hA₁sub : p₁.2 ⊆ p₁.1 := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hp₁).2).1
    have hA₂sub : p₂.2 ⊆ p₂.1 := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hp₂).2).1
    have h1 : p₁.2 = p₂.2 := Finset.map_injective (Fin.natAddEmb 6) (congrArg Prod.fst heq)
    have h2 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 :=
      Finset.map_injective (Fin.natAddEmb 6) (congrArg Prod.snd heq)
    have hU : p₁.1 = p₂.1 := by
      rw [← Finset.union_sdiff_of_subset hA₁sub, ← Finset.union_sdiff_of_subset hA₂sub, h2, h1]
    exact Sigma.ext hU (by rw [h1])
  let S : Finset (Finset (Fin (6 + m)) × Finset (Fin (6 + m))) := pairsSig.image toPair
  have hScard : S.card = m.choose (ℓ - 6) * (6 + m - ℓ).choose r := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    have hsum : ∑ U ∈ fixedSets, (U.powersetCard r).card =
        fixedSets.card * (6 + m - ℓ).choose r := by
      calc ∑ U ∈ fixedSets, (U.powersetCard r).card
          = ∑ _U ∈ fixedSets, (6 + m - ℓ).choose r := by
            refine Finset.sum_congr rfl fun U hU => ?_
            rw [Finset.card_powersetCard, (Finset.mem_powersetCard.1 hU).2]
        _ = fixedSets.card * (6 + m - ℓ).choose r := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsub : m - (ℓ - 6) = 6 + m - ℓ := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  -- Verify each restriction pair `(T, F) ∈ S` leaves a link with `β̃₁ = 1`.
  refine ⟨S, hScard.ge, ?_⟩
  intro T F hTFmem
  obtain ⟨⟨U, A⟩, hUA, hpairEq⟩ := Finset.mem_image.1 hTFmem
  obtain ⟨hUmem, hAmem⟩ := Finset.mem_sigma.1 hUA
  have hUcard : U.card = 6 + m - ℓ := (Finset.mem_powersetCard.1 hUmem).2
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.1 hAmem
  have hTeq : T = A.map (Fin.natAddEmb 6) := (congrArg Prod.fst hpairEq).symm
  have hFeq : F = (U \ A).map (Fin.natAddEmb 6) := (congrArg Prod.snd hpairEq).symm
  have hTFdisj : Disjoint T F := by
    rw [hTeq, hFeq]
    exact (Finset.disjoint_map (Fin.natAddEmb 6)).2 disjoint_sdiff_self_right
  have hTUFeq : T ∪ F = U.map (Fin.natAddEmb 6) := by
    rw [hTeq, hFeq, ← Finset.map_union, Finset.union_sdiff_of_subset hAsub]
  have hcompl : (T ∪ F)ᶜ.card = ℓ := by
    rw [Finset.card_compl, Fintype.card_fin, hTUFeq, Finset.card_map, hUcard]
    omega
  have hTmem : T ∈ Δ.faces := by
    rw [hTeq, mem_wedgeJoinSkeleton_faces, leftProjection_map_natAddEmb,
      rightProjection_map_natAddEmb, hAcard]
    exact ⟨wedgeCircleSphereComplex.empty_mem, le_rfl⟩
  let W := (T ∪ F)ᶜ
  have hcast_mem_W (i : Fin 6) : Fin.castAdd m i ∈ W := by
    simp only [W, Finset.mem_compl, hTUFeq, Finset.mem_map, Fin.natAddEmb_apply]
    rintro ⟨_, _, _⟩
    fin_index
  have hWT : Disjoint W T :=
    Finset.disjoint_of_subset_right Finset.subset_union_left disjoint_compl_left
  refine ⟨hTFdisj, hcompl, hTmem, W, Finset.Subset.refl W, hcompl.symm ▸ hsℓ, ?_⟩
  let embW : Fin 6 ↪o {x : Fin (6 + m) // x ∈ W} :=
    { toFun := fun i => ⟨Fin.castAdd m i, hcast_mem_W i⟩
      inj' := fun _ _ h => Fin.castAdd_injective 6 m (congrArg Subtype.val h)
      map_rel_iff' := Iff.rfl }
  have hlink_eq : Δ.linkInduced T W hTmem = wedgeCircleSphereComplex.map embW.toEmbedding := by
    subst hTeq
    exact linkInduced_wedgeJoinSkeleton_eq_map hAcard hWT hcast_mem_W hTmem
  have hbetti : (Δ.linkInduced T W hTmem).reducedBetti ℚ 1 = 1 := by
    rw [hlink_eq, reducedBetti_map ℚ embW wedgeCircleSphereComplex 1,
      wedgeCircleSphereComplex_reducedBetti_one ℚ]
  exact not_whiteheadCollapsible_of_reducedBetti_pos ℚ (hbetti ▸ Nat.zero_lt_one)

private theorem choose_le_pow_mul_choose_sub (k : ℕ) :
    ∀ {n ℓ : ℕ}, k ≤ ℓ → ℓ ≤ n → n.choose ℓ ≤ n ^ k * (n - k).choose (ℓ - k) := by
  induction k with
  | zero =>
    intro n ℓ _ _
    simp
  | succ k ih =>
    intro n ℓ hk hℓn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hstep : (n' + 1).choose (ℓ' + 1) ≤ (n' + 1) * n'.choose ℓ' := by
      calc (n' + 1).choose (ℓ' + 1)
          ≤ (n' + 1).choose (ℓ' + 1) * (ℓ' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ')
        _ = (n' + 1) * n'.choose ℓ' := (Nat.add_one_mul_choose_eq n' ℓ').symm
    have hrec := ih (n := n') (ℓ := ℓ') (by omega) (by omega)
    have hpow : n' ^ k ≤ (n' + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n') k
    calc (n' + 1).choose (ℓ' + 1)
        ≤ (n' + 1) * n'.choose ℓ' := hstep
      _ ≤ (n' + 1) * (n' ^ k * (n' - k).choose (ℓ' - k)) := Nat.mul_le_mul_left _ hrec
      _ ≤ (n' + 1) * ((n' + 1) ^ k * (n' - k).choose (ℓ' - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (n' + 1) ^ (k + 1) * (n' + 1 - (k + 1)).choose (ℓ' + 1 - (k + 1)) := by
          rw [Nat.succ_sub_succ, Nat.succ_sub_succ, pow_succ']
          ring

private theorem two_pow_le_succ_mul_choose_half (t : ℕ) :
    2 ^ t ≤ (t + 1) * t.choose (t / 2) := by
  calc 2 ^ t
      = ∑ i ∈ Finset.range (t + 1), t.choose i := (Nat.sum_range_choose t).symm
    _ ≤ ∑ _i ∈ Finset.range (t + 1), t.choose (t / 2) :=
        Finset.sum_le_sum fun i _ => Nat.choose_le_middle i t
    _ = (t + 1) * t.choose (t / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem ac0_size_lower_bound_wedgeJoinSkeleton_aux {m r s d c : ℕ}
    (hs : 6 ≤ s) (hn : s * (16 * s + 1) ^ d ≤ 6 + m)
    (hchoose : (6 + m - (6 + m) / (16 * s + 1) ^ d).choose
        ((6 + m - (6 + m) / (16 * s + 1) ^ d) / 2) ≤
      c * (6 + m - (6 + m) / (16 * s + 1) ^ d).choose r)
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (6 + m) 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single (wedgeJoinSkeleton m r).outsideIndicator))
    (hd : C.depth ≤ d) :
    2 ^ s ≤ c * (6 + m + 1) ^ 7 * C.size := by
  let n := 6 + m
  let ℓ := n / (16 * s + 1) ^ d
  have hsℓ : s ≤ ℓ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hn
  have hℓn : ℓ ≤ n := Nat.div_le_self n _
  have hpers := wedgeJoinSkeleton_hasLinkPersistenceCount
    (m := m) (r := r) (ℓ := ℓ) (s := s) hs hsℓ hℓn
  have hlb := ac0_size_lower_bound_of_hasLinkPersistenceCount hC hd (by omega) hn hpers
  let M := m.choose (ℓ - 6) * (n - ℓ).choose r
  let Ntot := n.choose ℓ * 2 ^ (n - ℓ)
  have hNpos : 0 < Ntot :=
    Nat.mul_pos (Nat.choose_pos hℓn) (pow_pos (by norm_num) (n - ℓ))
  -- Compare total restriction count `Ntot` against the persistent family count `M`.
  have hratio : Ntot ≤ c * (n + 1) ^ 7 * M := by
    have hc1 : n.choose ℓ ≤ n ^ 6 * m.choose (ℓ - 6) := by
      have h := choose_le_pow_mul_choose_sub 6 (n := n) (ℓ := ℓ) (by omega) hℓn
      simpa only [n, Nat.add_sub_cancel_left] using h
    have hc2 : 2 ^ (n - ℓ) ≤ (n - ℓ + 1) * (n - ℓ).choose ((n - ℓ) / 2) :=
      two_pow_le_succ_mul_choose_half (n - ℓ)
    have hpow : n ^ 6 * (n - ℓ + 1) ≤ (n + 1) ^ 7 := by
      calc n ^ 6 * (n - ℓ + 1)
          ≤ (n + 1) ^ 6 * (n + 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) 6) (by omega)
        _ = (n + 1) ^ 7 := by ring
    calc Ntot
        = n.choose ℓ * 2 ^ (n - ℓ) := rfl
      _ ≤ (n ^ 6 * m.choose (ℓ - 6)) * ((n - ℓ + 1) * (n - ℓ).choose ((n - ℓ) / 2)) :=
          Nat.mul_le_mul hc1 hc2
      _ ≤ (n ^ 6 * m.choose (ℓ - 6)) * ((n - ℓ + 1) * (c * (n - ℓ).choose r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose)
      _ = c * (n ^ 6 * (n - ℓ + 1)) * M := by ring
      _ ≤ c * (n + 1) ^ 7 * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left c hpow)
  refine Nat.le_of_mul_le_mul_right (?_ : 2 ^ s * Ntot ≤ c * (n + 1) ^ 7 * C.size * Ntot) hNpos
  calc 2 ^ s * Ntot
      ≤ 2 ^ s * (c * (n + 1) ^ 7 * M) := Nat.mul_le_mul_left _ hratio
    _ = c * (n + 1) ^ 7 * (2 ^ s * M) := by ring
    _ ≤ c * (n + 1) ^ 7 * (C.size * Ntot) := Nat.mul_le_mul_left _ hlb
    _ = c * (n + 1) ^ 7 * C.size * Ntot := by ring

/-- Unbounded-fan-in `AC⁰` circuit size lower bound `2 ^ s ≤ (6 + m + 1) ^ 7 * C.size` on the
asymmetric, zero-Euler-characteristic complex `wedgeJoinSkeleton m r` with `(m, s, d)`-tuned
threshold `r = (6 + m - (6 + m) / (16 * s + 1) ^ d) / 2` (valid for all `d`, including `d = 0`).

This is a per-`(m, s, d)` depth-`≤ d` circuit lower bound rather than a single `(s, d)`-independent
family across all depths; for the fixed `(s, d)`-independent family `wedgeJoinSkeleton m (m / 2)`
at all depths `d ≥ 1`, see `ac0_size_lower_bound_wedgeJoinSkeleton_half`. -/
theorem ac0_size_lower_bound_wedgeJoinSkeleton {m s d : ℕ}
    (hs : 6 ≤ s) (hn : s * (16 * s + 1) ^ d ≤ 6 + m)
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (6 + m) 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single
        (wedgeJoinSkeleton m ((6 + m - (6 + m) / (16 * s + 1) ^ d) / 2)).outsideIndicator))
    (hd : C.depth ≤ d) :
    2 ^ s ≤ (6 + m + 1) ^ 7 * C.size := by
  simpa only [one_mul] using
    ac0_size_lower_bound_wedgeJoinSkeleton_aux (c := 1) hs hn (by rw [one_mul]) hC hd

private theorem pow_le_sub_pow_add_mul (x y : ℕ) (hy : y ≤ x) :
    ∀ k : ℕ, x ^ (k + 1) ≤ (x - y) ^ (k + 1) + (k + 1) * y * x ^ k
  | 0 => by
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, mul_one]
    omega
  | k + 1 => by
    have ih := pow_le_sub_pow_add_mul x y hy k
    have hsplit : x = (x - y) + y := (Nat.sub_add_cancel hy).symm
    have hsub_le : (x - y) ^ (k + 1) ≤ x ^ (k + 1) := Nat.pow_le_pow_left (Nat.sub_le x y) _
    have hmul : x * (x - y) ^ (k + 1) = (x - y) ^ (k + 2) + y * (x - y) ^ (k + 1) := by
      calc x * (x - y) ^ (k + 1)
          = ((x - y) + y) * (x - y) ^ (k + 1) := congrArg (· * _) hsplit
        _ = (x - y) ^ (k + 2) + y * (x - y) ^ (k + 1) := by ring
    calc x ^ (k + 2)
        = x * x ^ (k + 1) := by ring
      _ ≤ x * ((x - y) ^ (k + 1) + (k + 1) * y * x ^ k) := Nat.mul_le_mul_left x ih
      _ = x * (x - y) ^ (k + 1) + (k + 1) * y * x ^ (k + 1) := by ring
      _ = (x - y) ^ (k + 2) + y * (x - y) ^ (k + 1) + (k + 1) * y * x ^ (k + 1) := by rw [hmul]
      _ ≤ (x - y) ^ (k + 2) + y * x ^ (k + 1) + (k + 1) * y * x ^ (k + 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left y hsub_le) _) _
      _ = (x - y) ^ (k + 2) + (k + 1 + 1) * y * x ^ (k + 1) := by ring

private theorem pow_le_two_mul_sub_pow {x y k : ℕ} (hy : y ≤ x) (h : 2 * k * y ≤ x) :
    x ^ k ≤ 2 * (x - y) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := pow_le_sub_pow_add_mul x y hy k
    have h2 : 2 * ((k + 1) * y * x ^ k) ≤ x ^ (k + 1) := by
      calc 2 * ((k + 1) * y * x ^ k)
          = (2 * (k + 1) * y) * x ^ k := by ring
        _ ≤ x * x ^ k := Nat.mul_le_mul_right _ h
        _ = x ^ (k + 1) := by ring
    omega

private theorem choose_half_le_two_mul_choose_half_right {m ℓ : ℕ}
    (hℓ6 : 6 ≤ ℓ) (h2ℓ : 2 * ℓ ^ 2 ≤ m) :
    (6 + m - ℓ).choose ((6 + m - ℓ) / 2) ≤ 2 * (6 + m - ℓ).choose (m / 2) := by
  set t := 6 + m - ℓ
  set a := t / 2
  set b := m / 2
  have hℓsq : ℓ ≤ ℓ ^ 2 := by
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
      _ ≤ ℓ * ℓ := Nat.mul_le_mul_left ℓ (by omega)
      _ = ℓ ^ 2 := by ring
  have hbt : b ≤ t := by omega
  have hab : a ≤ b := by omega
  set δ := b - a
  have hratio : t.choose a * (t - b + 1) ^ δ ≤ t.choose b * b ^ δ := by
    have h := Nat.choose_sub_mul_pow_le (m := t) (ℓ := b) (s := δ) (Nat.sub_le b a) hbt
    rwa [Nat.sub_sub_self hab] at h
  have hpow : b ^ δ ≤ 2 * (t - b + 1) ^ δ := by
    by_cases hle : b ≤ t - b + 1
    · exact (Nat.pow_le_pow_left hle δ).trans (Nat.le_mul_of_pos_left _ (by omega))
    · set y := b - (t - b + 1)
      have hy : y ≤ b := Nat.sub_le _ _
      have hby : b - y = t - b + 1 := Nat.sub_sub_self (by omega)
      have h2δy : 2 * δ * y ≤ b := by
        calc 2 * δ * y
            ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
          _ = ℓ ^ 2 := by ring
          _ ≤ b := by omega
      have hres := pow_le_two_mul_sub_pow hy h2δy
      rwa [hby] at hres
  have hpos : 0 < (t - b + 1) ^ δ := pow_pos (Nat.succ_pos _) δ
  refine Nat.le_of_mul_le_mul_right (?_ :
    t.choose a * (t - b + 1) ^ δ ≤ 2 * t.choose b * (t - b + 1) ^ δ) hpos
  calc t.choose a * (t - b + 1) ^ δ
      ≤ t.choose b * b ^ δ := hratio
    _ ≤ t.choose b * (2 * (t - b + 1) ^ δ) := Nat.mul_le_mul_left _ hpow
    _ = 2 * t.choose b * (t - b + 1) ^ δ := by ring

private theorem exists_max_switching_param {m s d : ℕ}
    (hs : 6 ≤ s) (hd1 : 1 ≤ d) (hn : s * (16 * s + 1) ^ d ≤ 6 + m) :
    ∃ s', s ≤ s' ∧ s' * (16 * s' + 1) ^ d ≤ 6 + m ∧
      2 * ((6 + m) / (16 * s' + 1) ^ d) ^ 2 ≤ m := by
  -- Maximize `s'` subject to `s' * (16 * s' + 1) ^ d ≤ 6 + m`.
  let n := 6 + m
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun s' => s' * (16 * s' + 1) ^ d ≤ n
  have hs_le_n : s ≤ n :=
    (Nat.le_mul_of_pos_right s (pow_pos (by omega) d)).trans hn
  have hs_mem : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn⟩
  let s' := S.max' ⟨s, hs_mem⟩
  have hs'_mem : s' ∈ S := Finset.max'_mem S ⟨s, hs_mem⟩
  have hss' : s ≤ s' := Finset.le_max' S s hs_mem
  have hs'_le : s' * (16 * s' + 1) ^ d ≤ n := (Finset.mem_filter.1 hs'_mem).2
  have hs'_gt : n < (s' + 1) * (16 * (s' + 1) + 1) ^ d := by
    by_contra hle
    push Not at hle
    have hsucc_le_n : s' + 1 ≤ n :=
      (Nat.le_mul_of_pos_right (s' + 1) (pow_pos (by omega) d)).trans hle
    have hsucc_mem : s' + 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩
    have hle_max := Finset.le_max' S (s' + 1) hsucc_mem
    omega
  refine ⟨s', hss', hs'_le, ?_⟩
  -- Deduce `2 * ℓ ^ 2 + 6 ≤ n` from maximality of `s'`.
  set q := 16 * s' + 1
  set ℓ := n / q ^ d
  have hq : 97 ≤ q := by omega
  have hq16 : (q + 16) ^ 2 ≤ 2 * q ^ 2 := by
    have h32 : 32 * q + 256 ≤ q * q := by
      calc 32 * q + 256
          ≤ 32 * q + 3 * q := by omega
        _ = 35 * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (by omega)
    calc (q + 16) ^ 2
        = q * q + (32 * q + 256) := by ring
      _ ≤ q * q + q * q := Nat.add_le_add_left h32 _
      _ = 2 * q ^ 2 := by ring
  have hqpow : (q + 16) ^ (2 * d) ≤ 2 ^ d * q ^ (2 * d) := by
    calc (q + 16) ^ (2 * d)
        = ((q + 16) ^ 2) ^ d := pow_mul _ _ _
      _ ≤ (2 * q ^ 2) ^ d := Nat.pow_le_pow_left hq16 d
      _ = 2 ^ d * (q ^ 2) ^ d := mul_pow _ _ _
      _ = 2 ^ d * q ^ (2 * d) := by rw [← pow_mul]
  have hℓmul : ℓ * q ^ d ≤ (s' + 1) * (q + 16) ^ d := by
    have h1 : ℓ * q ^ d ≤ n := Nat.div_mul_le_self n (q ^ d)
    have hqeq : 16 * (s' + 1) + 1 = q + 16 := by omega
    rw [hqeq] at hs'_gt
    exact h1.trans hs'_gt.le
  have hℓsq : ℓ ^ 2 ≤ (s' + 1) ^ 2 * 2 ^ d := by
    have hpos : 0 < q ^ (2 * d) := pow_pos (by omega) (2 * d)
    refine Nat.le_of_mul_le_mul_right (?_ :
      ℓ ^ 2 * q ^ (2 * d) ≤ (s' + 1) ^ 2 * 2 ^ d * q ^ (2 * d)) hpos
    calc ℓ ^ 2 * q ^ (2 * d)
        = (ℓ * q ^ d) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      _ ≤ ((s' + 1) * (q + 16) ^ d) ^ 2 := Nat.pow_le_pow_left hℓmul 2
      _ = (s' + 1) ^ 2 * (q + 16) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      _ ≤ (s' + 1) ^ 2 * (2 ^ d * q ^ (2 * d)) := Nat.mul_le_mul_left _ hqpow
      _ = (s' + 1) ^ 2 * 2 ^ d * q ^ (2 * d) := by ring
  -- Bound `2 * (s' + 1) ^ 2 * 2 ^ d + 6 ≤ s' * q ^ d` by induction on `d ≥ 1`.
  have hbase_all : ∀ k : ℕ, 2 * (s' + 1) ^ 2 * 2 ^ (k + 1) + 6 ≤ s' * q ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hs6 : 6 ≤ s' := by omega
      have h1 : 8 * s' + 10 ≤ 12 * s' * s' := by
        calc 8 * s' + 10
            ≤ 8 * s' + 2 * s' := by omega
          _ = 10 * s' := by ring
          _ ≤ (12 * s') * s' := Nat.mul_le_mul_right s' (by omega)
      have hsq : 2 * (s' + 1) ^ 2 * 2 + 6 ≤ s' * (16 * s' + 1) := by
        calc 2 * (s' + 1) ^ 2 * 2 + 6
            = 4 * s' * s' + (8 * s' + 10) := by ring
          _ ≤ 4 * s' * s' + 12 * s' * s' := Nat.add_le_add_left h1 _
          _ = 16 * s' * s' := by ring
          _ ≤ 16 * s' * s' + s' := Nat.le_add_right _ _
          _ = s' * (16 * s' + 1) := by ring
      simpa only [Nat.zero_add, pow_one, q] using hsq
    | succ k ih =>
      calc 2 * (s' + 1) ^ 2 * 2 ^ (k + 2) + 6
          ≤ 2 * (2 * (s' + 1) ^ 2 * 2 ^ (k + 1) + 6) := by
            have : 2 * (s' + 1) ^ 2 * 2 ^ (k + 2) = 2 * (2 * (s' + 1) ^ 2 * 2 ^ (k + 1)) := by
              rw [pow_succ]
              ring
            omega
        _ ≤ 2 * (s' * q ^ (k + 1)) := Nat.mul_le_mul_left 2 ih
        _ ≤ q * (s' * q ^ (k + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = s' * q ^ (k + 2) := by
            rw [pow_succ]
            ring
  have hbase : 2 * (s' + 1) ^ 2 * 2 ^ d + 6 ≤ s' * q ^ d :=
    Nat.sub_add_cancel hd1 ▸ hbase_all (d - 1)
  have hfinal : 2 * ℓ ^ 2 + 6 ≤ n := by
    calc 2 * ℓ ^ 2 + 6
        ≤ 2 * ((s' + 1) ^ 2 * 2 ^ d) + 6 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hℓsq) 6
      _ = 2 * (s' + 1) ^ 2 * 2 ^ d + 6 := by ring
      _ ≤ s' * q ^ d := hbase
      _ ≤ n := hs'_le
  omega

/-- Unbounded-fan-in `AC⁰` circuit size lower bound `2 ^ s ≤ 2 * (6 + m + 1) ^ 7 * C.size` on the
fixed `(s, d)`-independent asymmetric, zero-Euler-characteristic family
`wedgeJoinSkeleton m (m / 2)` for every depth `d ≥ 1`.

Unlike `ac0_size_lower_bound_wedgeJoinSkeleton`, the threshold `r = m / 2` depends only on `m` (not
on `s` or `d`), establishing a finite exponential depth-`d` size lower bound across all `6 ≤ s`,
`1 ≤ d`, `s * (16 * s + 1) ^ d ≤ 6 + m` on the single `m`-indexed family
`(wedgeJoinSkeleton m (m / 2)).outsideIndicator`. -/
theorem ac0_size_lower_bound_wedgeJoinSkeleton_half {m s d : ℕ}
    (hs : 6 ≤ s) (hd1 : 1 ≤ d) (hn : s * (16 * s + 1) ^ d ≤ 6 + m)
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (6 + m) 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single (wedgeJoinSkeleton m (m / 2)).outsideIndicator))
    (hd : C.depth ≤ d) :
    2 ^ s ≤ 2 * (6 + m + 1) ^ 7 * C.size := by
  obtain ⟨s', hss', hs'_le, h2ℓ⟩ := exists_max_switching_param hs hd1 hn
  have hs'6 : 6 ≤ s' := hs.trans hss'
  have hs'ℓ : s' ≤ (6 + m) / (16 * s' + 1) ^ d :=
    Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hs'_le
  have hmain := ac0_size_lower_bound_wedgeJoinSkeleton_aux (c := 2) hs'6 hs'_le
    (choose_half_le_two_mul_choose_half_right (by omega) h2ℓ) hC hd
  exact (Nat.pow_le_pow_right (by omega) hss').trans hmain

end Cslib.Combinatorics.AbstractSimplicialComplex
