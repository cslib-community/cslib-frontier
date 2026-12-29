/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.BipartiteRelabel

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Uniprimitive Split-or-Johnson

Formalizes Babai's **Uniprimitive Split-or-Johnson** theorem ([Babai2017GraphIsomorphism], Section
7; Helfgott-Bajpai-Dona, Theorem 5.3) directly atop `ChoiceTree.lean`, `Bipartite.lean`,
`BipartiteRelabel.lean`, and `DesignLemma.lean`.

Given a classical coherent configuration `c : Γ → Γ → ℕ` on a finite type `Γ` that is uniprimitive
(`IsUniprimitive univ c`) and a threshold `t` satisfying the sharp bound
`Fintype.card Γ ≤ 2 * t + 1`, the canonical choice tree `soj c t`:

1. is live (`(soj c t).Live`),
2. has at most `2 ^ (129 * (Nat.clog 2 (Fintype.card Γ) + 2) ^ 2)` root-to-leaf paths,
3. produces exclusively valid leaves (`ValidOut univ t`): either an admissible colored
   `t`-partition of `Γ` or a cell-based Johnson embedding in `Γ` on strictly more than `t` points,
4. produces Johnson embeddings whose ideal-point cells are pairwise disjoint from the carrier
   (`soj_johnson_disjoint`), and
5. commutes identically with `Equiv.Perm Γ` relabeling (`split_or_johnson_relabel`), carrying
   reachable leaves equivariantly (`split_or_johnson_reach`).

Also provides `CellJohnson.trim` (`trimOut`), restricting `CellJohnson.embed` to `carrier` while
preserving validity and `Equiv.Perm` equivariance for downstream alignment routines.

## Implementation note

This module formalizes the pure-combinatorial canonical choice tree (`soj` and `sojAt` are
`noncomputable`, built atop `Bipartite.bsoj`). Executable `Turing.MultiTapeTM`
`ComputableInPolyTime` single-node expansion and alignment routines live in the downstream Babai
algorithmic track (`CslibFrontier/Algorithms/GraphIsomorphism/Babai/SoJ/`, tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`).

## Main definitions

* `extendPart`, `extendOut`: extend a colored partition of `V₁` to `univ` using an ambient vertex
  coloring outside `V₁` while leaving Johnson embeddings unchanged.
* `sojAt`, `soj`: the Uniprimitive Split-or-Johnson choice tree after individualizing `x` and
  across all `x ∈ Γ`.
* `CellJohnson.trim`, `trimOut`: trim a cell-based Johnson embedding so `embed` vanishes outside
  `carrier`.

## Main results

* `three_le_card_of_isUniprimitive`: every uniprimitive classical coherent configuration has at
  least `3` vertices.
* `extendPart_valid`, `extendOut_valid`: validity of extended colored partitions and leaves.
* `sojAt_root_bInv`: root-to-bipartite `BInv` handoff for `sojAt` when a big color class exists.
* `sojAt_spec`, `split_or_johnson`: liveness, `2 ^ (129 * (Nat.clog 2 |Γ| + 2) ^ 2)` path-count
  bound, and leaf validity under the sharp threshold `Fintype.card Γ ≤ 2 * t + 1` (requiring no
  upper bound `t < Fintype.card Γ`).
* `sojAt_relabel`, `split_or_johnson_relabel`, `split_or_johnson_reach`,
  `split_or_johnson_act_of_aut`: exact `Equiv.Perm Γ` canonicity and equivariance corollaries.
* `soj_johnson_disjoint`, `CellJohnson.trim_smul`, `IsCellJohnson.trim`: carrier/cell
  disjointness for reachable Johnson leaves and equivariant validity of trimming.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [MainDef.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/MainDef.lean),
  [Main.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Main.lean),
  and
  [Trim.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Align/Trim.lean).
  Modified per Apache-2.0 Section 4(b): sharpened `split_or_johnson` and `sojAt_spec` from
  `Fintype.card Γ + 2 ≤ 2 * t` and `t < Fintype.card Γ` to the exact sharp threshold
  `Fintype.card Γ ≤ 2 * t + 1` (deriving `3 ≤ Fintype.card Γ` from uniprimitivity and handling
  `Fintype.card Γ ≤ t` directly); reused `bipartite_split_or_johnson_choiceTree`,
  `bsoj_cells_subset`, `IsCoherent2.isCoh2On_univ`, `IsCoh2On.inValency_eq_outValency`,
  `IsCoh2On.symm_of_large`, and `IsUniprimitive.exists_common` from `CoherentConfig` and
  `SplitOrJohnson`; added `soj_johnson_disjoint`, `CellJohnson.trim`, scoped `simp`/`grind` APIs,
  and concrete small-graph positive and sharpness-boundary witnesses (`Fin 3`, `C_5`, and
  `J(5, 2)`).
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2 (Theorem 5.3, Exercise B.7).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SplitOrJohnson

open Finset Pointwise Cslib.Combinatorics.CoherentConfig Cslib.ForMathlib.SimpleGraph

/-! ### Partition extension, trimming, and the Uniprimitive Split-or-Johnson procedure -/

section Defs

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Extend a colored partition of `V₁` to all of `Γ` by placing each color class of `col` outside
`V₁` into its own odd-numbered color class. -/
def extendPart (V₁ : Finset Γ) (col : Γ → ℕ) (p : ColoredPartition Γ ℕ) :
    ColoredPartition Γ ℕ where
  col y := if y ∈ V₁ then 2 * p.col y else 2 * col y + 1
  blk y := if y ∈ V₁ then p.blk y else univ.filter fun z => z ∉ V₁ ∧ col z = col y

/-- Evaluating `extendPart` on colors. -/
@[simp, scoped grind =] theorem extendPart_col (V₁ : Finset Γ) (col : Γ → ℕ)
    (p : ColoredPartition Γ ℕ) (y : Γ) :
    (extendPart V₁ col p).col y = if y ∈ V₁ then 2 * p.col y else 2 * col y + 1 := by
  rw [extendPart]

/-- Evaluating `extendPart` on blocks. -/
@[simp, scoped grind =] theorem extendPart_blk (V₁ : Finset Γ) (col : Γ → ℕ)
    (p : ColoredPartition Γ ℕ) (y : Γ) :
    (extendPart V₁ col p).blk y =
      if y ∈ V₁ then p.blk y else univ.filter fun z => z ∉ V₁ ∧ col z = col y := by
  rw [extendPart]

/-- Extend partition leaves of `Option (SplitJohnsonOut Γ)` by `extendPart`, keeping Johnson
embeddings and `none` unchanged. -/
@[expose] def extendOut (V₁ : Finset Γ) (col : Γ → ℕ) :
    Option (SplitJohnsonOut Γ) → Option (SplitJohnsonOut Γ)
  | some (.inl p) => some (.inl (extendPart V₁ col p))
  | some (.inr J) => some (.inr J)
  | none => none

/-- `extendOut` preserves `none`. -/
@[simp, scoped grind =] theorem extendOut_none (V₁ : Finset Γ) (col : Γ → ℕ) :
    extendOut V₁ col none = none := rfl

/-- `extendOut` extends a colored-partition leaf. -/
@[simp, scoped grind =] theorem extendOut_inl (V₁ : Finset Γ) (col : Γ → ℕ)
    (p : ColoredPartition Γ ℕ) :
    extendOut V₁ col (some (.inl p)) = some (.inl (extendPart V₁ col p)) := rfl

/-- `extendOut` leaves a Johnson-embedding leaf unchanged. -/
@[simp, scoped grind =] theorem extendOut_inr (V₁ : Finset Γ) (col : Γ → ℕ) (J : CellJohnson Γ) :
    extendOut V₁ col (some (.inr J)) = some (.inr J) := rfl

/-- Uniprimitive Split-or-Johnson after individualizing a single vertex `x : Γ`. -/
noncomputable def sojAt (c : Γ → Γ → ℕ) (t : ℕ) (x : Γ) : SplitJohnsonTree Γ :=
  let big := univ.filter fun y => t < (univ.filter fun z => c x z = c x y).card
  if big = ∅ then .leaf (some (.inl (ColoredPartition.ofColoring univ (c x))))
  else
    let aqua := big.image (c x)
    let pairs := ((big ×ˢ univ).filter fun p => c x p.2 ∉ aqua ∧ c p.1 p.2 ∉ aqua).image
      fun p => Nat.pair (c x p.2) (c p.1 p.2)
    if hp : pairs.Nonempty then
      let k := Nat.unpair (pairs.min' hp)
      (bsoj t big ((univ.filter fun y => c x y = k.1).image singleton)
          fun z s => decide (∃ y ∈ s, c z y = k.2)).bind
        fun o => .leaf (extendOut big (c x) o)
    else .leaf none

/-- **Uniprimitive Split-or-Johnson** ([Babai2017GraphIsomorphism], Section 7; Helfgott-Bajpai-Dona,
Theorem 5.3): branch over all vertices `x : Γ` and run `sojAt c t x`. -/
noncomputable def soj (c : Γ → Γ → ℕ) (t : ℕ) : SplitJohnsonTree Γ :=
  .node (univ.image fun x => (⟨[.inl x]⟩ : Choice Γ)) fun ch =>
    match ch.entries with
    | [.inl x] => sojAt c t x
    | _ => .leaf none

end Defs

section Trim

variable {α : Type*} [DecidableEq α]

/-- Trim a `CellJohnson` embedding so that `embed v = ∅` whenever `v ∉ carrier`. -/
def CellJohnson.trim (J : CellJohnson α) : CellJohnson α where
  carrier := J.carrier
  cells := J.cells
  subsetSize := J.subsetSize
  embed v := if v ∈ J.carrier then J.embed v else ∅

/-- Unfolding `CellJohnson.trim` on `carrier`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_carrier (J : CellJohnson α) :
    J.trim.carrier = J.carrier := by rw [CellJohnson.trim]

/-- Unfolding `CellJohnson.trim` on `cells`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_cells (J : CellJohnson α) :
    J.trim.cells = J.cells := by rw [CellJohnson.trim]

/-- Unfolding `CellJohnson.trim` on `subsetSize`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_subsetSize (J : CellJohnson α) :
    J.trim.subsetSize = J.subsetSize := by rw [CellJohnson.trim]

/-- Unfolding `CellJohnson.trim` on `embed`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_embed (J : CellJohnson α) (v : α) :
    J.trim.embed v = if v ∈ J.carrier then J.embed v else ∅ := by rw [CellJohnson.trim]

/-- Trim Johnson leaves while leaving partition leaves and `none` unchanged. -/
@[expose] def trimOut : Option (SplitJohnsonOut α) → Option (SplitJohnsonOut α)
  | some (.inr J) => some (.inr J.trim)
  | o => o

/-- `trimOut` preserves `none`. -/
@[simp, scoped grind =] theorem trimOut_none : trimOut (none : Option (SplitJohnsonOut α)) = none :=
  rfl

/-- `trimOut` preserves partition leaves. -/
@[simp, scoped grind =] theorem trimOut_inl (p : ColoredPartition α ℕ) :
    trimOut (some (.inl p)) = some (.inl p) := rfl

/-- `trimOut` trims Johnson leaves. -/
@[simp, scoped grind =] theorem trimOut_inr (J : CellJohnson α) :
    trimOut (some (.inr J)) = some (.inr J.trim) := rfl

/-- Trimming a `CellJohnson` commutes with `Equiv.Perm α`. -/
theorem CellJohnson.trim_smul (σ : Equiv.Perm α) (J : CellJohnson α) :
    (σ • J).trim = σ • J.trim := by
  refine CellJohnson.ext (by simp) (by simp) (by simp) (funext fun v => ?_)
  simp only [trim_embed, smul_carrier, smul_embed, ← inv_smul_mem_iff]
  split_ifs
  · rfl
  · exact (smul_finset_empty σ).symm

/-- `trimOut` commutes with `Equiv.Perm α`. -/
theorem trimOut_smul (σ : Equiv.Perm α) (o : Option (SplitJohnsonOut α)) :
    trimOut (σ • o) = σ • trimOut o := by
  rcases o with _ | p | J
  · rfl
  · rfl
  · simp only [Option.smul_some, Sum.smul_inr, trimOut_inr, CellJohnson.trim_smul]

/-- Trimming preserves `IsCellJohnson`. -/
theorem IsCellJohnson.trim {V : Finset α} {t : ℕ} {J : CellJohnson α}
    (h : IsCellJohnson V t J) : IsCellJohnson V t J.trim where
  carrier_subset := by rw [CellJohnson.trim_carrier]; exact h.carrier_subset
  threshold_lt_card := by rw [CellJohnson.trim_carrier]; exact h.threshold_lt_card
  two_le_subsetSize := by rw [CellJohnson.trim_subsetSize]; exact h.two_le_subsetSize
  two_mul_subsetSize_le := by
    rw [CellJohnson.trim_subsetSize, CellJohnson.trim_cells]
    exact h.two_mul_subsetSize_le
  cells_nonempty := by rw [CellJohnson.trim_cells]; exact h.cells_nonempty
  cells_disjoint := by rw [CellJohnson.trim_cells]; exact h.cells_disjoint
  maps_to v hv := by
    rw [CellJohnson.trim_carrier] at hv
    rw [CellJohnson.trim_embed, CellJohnson.trim_cells, CellJohnson.trim_subsetSize,
      ite_eq_left hv]
    exact h.maps_to v hv
  injOn v hv w hw he := by
    rw [CellJohnson.trim_carrier] at hv hw
    rw [CellJohnson.trim_embed, CellJohnson.trim_embed, ite_eq_left hv, ite_eq_left hw] at he
    exact h.injOn v hv w hw he
  surjOn T hT := by
    rw [CellJohnson.trim_cells, CellJohnson.trim_subsetSize] at hT
    obtain ⟨v, hv, hfv⟩ := h.surjOn T hT
    exact ⟨v, by rwa [CellJohnson.trim_carrier],
      by rw [CellJohnson.trim_embed, ite_eq_left hv, hfv]⟩

/-- Trimming preserves `ValidOut`. -/
theorem ValidOut.trim {V : Finset α} {t : ℕ} {o : Option (SplitJohnsonOut α)}
    (h : ValidOut V t o) : ValidOut V t (trimOut o) := by
  rcases o with _ | p | J
  · exact h
  · exact h
  · exact IsCellJohnson.trim h

end Trim

/-! ### Permutation relabeling canonicity -/

section Relabel

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- `extendPart` commutes with `Equiv.Perm Γ`. -/
theorem extendPart_smul (σ : Equiv.Perm Γ) (V₁ : Finset Γ) (col : Γ → ℕ)
    (p : ColoredPartition Γ ℕ) :
    σ • extendPart V₁ col p = extendPart (σ • V₁) (fun z => col (σ⁻¹ • z)) (σ • p) := by
  refine ColoredPartition.ext (funext fun v => ?_) (funext fun v => ?_)
  · simp only [smul_coloredPartition_col, extendPart_col, ← inv_smul_mem_iff]
  · simp only [smul_coloredPartition_blk, extendPart_blk, ← inv_smul_mem_iff]
    split_ifs with h
    · rfl
    · simpa only [smul_finset_univ] using
        (filter_smul_eq σ univ (q := fun z => z ∉ V₁ ∧ col z = col (σ⁻¹ • v)) fun _ => by
          simp only [inv_smul_smul]).symm

/-- `extendOut` commutes with `Equiv.Perm Γ`. -/
theorem extendOut_smul (σ : Equiv.Perm Γ) (V₁ : Finset Γ) (col : Γ → ℕ)
    (o : Option (SplitJohnsonOut Γ)) :
    σ • extendOut V₁ col o = extendOut (σ • V₁) (fun z => col (σ⁻¹ • z)) (σ • o) := by
  cases o with
  | none => rfl
  | some s =>
    cases s with
    | inl p => simp only [extendOut_inl, Option.smul_some, Sum.smul_inl, extendPart_smul]
    | inr J => rfl

private theorem pairs_smul (σ : Equiv.Perm Γ) (c : Γ → Γ → ℕ) (x : Γ) (B : Finset Γ)
    (aq : Finset ℕ) :
    (((σ • B) ×ˢ univ).filter fun q => c x (σ⁻¹ • q.2) ∉ aq ∧
        c (σ⁻¹ • q.1) (σ⁻¹ • q.2) ∉ aq).image
      (fun p => Nat.pair (c x (σ⁻¹ • p.2)) (c (σ⁻¹ • p.1) (σ⁻¹ • p.2))) =
    ((B ×ˢ univ).filter fun p => c x p.2 ∉ aq ∧ c p.1 p.2 ∉ aq).image
      fun p => Nat.pair (c x p.2) (c p.1 p.2) := by
  ext m
  simp only [mem_image, mem_filter, mem_product, mem_univ, and_true, Prod.exists]
  refine ⟨fun ⟨a, b, ⟨ha, h1, h2⟩, h⟩ => ⟨σ⁻¹ • a, σ⁻¹ • b, ⟨inv_smul_mem_iff.mpr ha, h1, h2⟩, h⟩,
    fun ⟨a, b, ⟨ha, h1, h2⟩, h⟩ => ⟨σ • a, σ • b, ⟨smul_mem_smul_finset ha, ?_, ?_⟩, ?_⟩⟩
  · simpa only [inv_smul_smul] using h1
  · simpa only [inv_smul_smul] using h2
  · simpa only [inv_smul_smul] using h

/-- **`sojAt` is canonical under `Equiv.Perm Γ`.** -/
theorem sojAt_relabel (σ : Equiv.Perm Γ) (c : Γ → Γ → ℕ) (t : ℕ) (x : Γ) :
    sojAt (relab2 σ c) t (σ • x) = (sojAt c t x).act σ := by
  have hr : ∀ a b, relab2 σ c a b = c (σ⁻¹ • a) (σ⁻¹ • b) := fun a b => relab2_apply σ c a b
  have hx : relab2 σ c (σ • x) = fun z => c x (σ⁻¹ • z) := funext fun z => by
    rw [hr, inv_smul_smul]
  have hcls (y : Γ) : (univ.filter fun z => c x (σ⁻¹ • z) = c x (σ⁻¹ • y)).card =
      (univ.filter fun z => c x z = c x (σ⁻¹ • y)).card := by
    simpa only [smul_finset_univ, inv_smul_smul] using
      card_filter_smul_finset σ univ (fun z => c x (σ⁻¹ • z) = c x (σ⁻¹ • y))
  have hbig : (univ.filter fun y => t < (univ.filter fun z => c x z = c x (σ⁻¹ • y)).card) =
      σ • univ.filter fun y => t < (univ.filter fun z => c x z = c x y).card := by
    simpa only [smul_finset_univ] using
      filter_smul_eq σ univ (q := fun y => t < (univ.filter fun z => c x z = c x y).card)
        fun _ => by simp only [inv_smul_smul]
  rw [sojAt, sojAt]
  dsimp only
  simp only [hx, hr, inv_smul_smul, hcls, hbig, smul_finset_eq_empty, image_smul_finset, pairs_smul]
  set B := univ.filter fun y => t < (univ.filter fun z => c x z = c x y).card
  set P := ((B ×ˢ univ).filter fun p => c x p.2 ∉ B.image (c x) ∧
    c p.1 p.2 ∉ B.image (c x)).image (fun p => Nat.pair (c x p.2) (c p.1 p.2))
  by_cases hB : B = ∅
  · rw [ite_eq_left hB, ite_eq_left hB, ChoiceTree.act_leaf, Option.smul_some, Sum.smul_inl]
    exact congrArg (ChoiceTree.leaf ∘ some ∘ Sum.inl) <| by
      simpa only [smul_finset_univ] using ofColoring_smul σ univ fun y => by
        simp only [inv_smul_smul]
  rw [ite_eq_right hB, ite_eq_right hB]
  by_cases hP : P.Nonempty
  · rw [dite_eq_left hP, dite_eq_left hP]
    generalize Nat.unpair (P.min' hP) = k
    have hV₂ : (univ.filter fun y => c x (σ⁻¹ • y) = k.1).image (singleton : Γ → Finset Γ) =
        σ • (univ.filter fun y => c x y = k.1).image (singleton : Γ → Finset Γ) := by
      have hf : (univ.filter fun y => c x (σ⁻¹ • y) = k.1) = σ • univ.filter fun y => c x y = k.1 :=
        by simpa only [smul_finset_univ] using
          filter_smul_eq σ univ (q := fun y => c x y = k.1) fun _ => by simp only [inv_smul_smul]
      rw [hf, image_smul_finset, ← image_smul_comp]
      exact image_congr fun y _ => (smul_finset_singleton y).symm
    have hA : (fun z (s : Finset Γ) => decide (∃ y ∈ s, c (σ⁻¹ • z) (σ⁻¹ • y) = k.2)) =
        relab2 σ fun z s => decide (∃ y ∈ s, c z y = k.2) := funext fun z => funext fun s => by
      rw [relab2_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        exists_mem_smul_finset]
    rw [hV₂, hA, bipartite_split_or_johnson_relabel]
    exact ChoiceTree.act_bind_of_eq σ _ fun o => by
      simp only [ChoiceTree.act_leaf, extendOut_smul]
  · rw [dite_eq_right hP, dite_eq_right hP]
    rfl

/-- **Uniprimitive Split-or-Johnson is canonical**: relabeling `c` by `σ : Equiv.Perm Γ` relabels
the choice tree `soj c t` by `ChoiceTree.act σ`. -/
theorem split_or_johnson_relabel (σ : Equiv.Perm Γ) (c : Γ → Γ → ℕ) (t : ℕ) :
    soj (relab2 σ c) t = (soj c t).act σ := by
  rw [soj, soj, ChoiceTree.act_node]
  congr 1
  · ext ch
    rw [mem_smul_finset]
    constructor
    · intro h
      obtain ⟨x, -, rfl⟩ := mem_image.mp h
      refine ⟨⟨[.inl (σ⁻¹ • x)]⟩, mem_image.mpr ⟨σ⁻¹ • x, mem_univ _, rfl⟩, Choice.ext ?_⟩
      simp only [Choice.smul_entries, List.map_cons, List.map_nil, Sum.smul_inl, smul_inv_smul]
    · rintro ⟨_, h, rfl⟩
      obtain ⟨x, -, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨σ • x, mem_univ _, Choice.ext rfl⟩
  · funext ch
    rcases ch with ⟨entries⟩
    match entries with
    | [] => simp only [Choice.smul_entries, List.map_nil, ChoiceTree.act_leaf, Option.smul_none]
    | [.inr s] =>
      simp only [Choice.smul_entries, List.map_cons, List.map_nil, Sum.smul_inr,
        ChoiceTree.act_leaf, Option.smul_none]
    | .inl a :: b :: rest =>
      simp only [Choice.smul_entries, List.map_cons, Sum.smul_inl, ChoiceTree.act_leaf,
        Option.smul_none]
    | .inr a :: b :: rest =>
      simp only [Choice.smul_entries, List.map_cons, Sum.smul_inr, ChoiceTree.act_leaf,
        Option.smul_none]
    | [.inl x] =>
      simp only [Choice.smul_entries, List.map_cons, List.map_nil, Sum.smul_inl]
      rw [← sojAt_relabel, smul_inv_smul]

/-- **Isomorphism transfer**: `σ` transports reachable leaves of `soj c t` bijectively onto
reachable leaves of `soj (relab2 σ c) t`. -/
theorem split_or_johnson_reach (σ : Equiv.Perm Γ) (c : Γ → Γ → ℕ) (t : ℕ)
    (o : Option (SplitJohnsonOut Γ)) :
    (soj (relab2 σ c) t).Reach (σ • o) ↔ (soj c t).Reach o := by
  rw [split_or_johnson_relabel, ChoiceTree.reach_act]

/-- Automorphisms of `c` leave `soj c t` invariant under `ChoiceTree.act`. -/
theorem split_or_johnson_act_of_aut {σ : Equiv.Perm Γ} {c : Γ → Γ → ℕ} {t : ℕ}
    (hσ : relab2 σ c = c) : (soj c t).act σ = soj c t := by
  rw [← split_or_johnson_relabel, hσ]

end Relabel

/-! ### Validity, sharp cost bound, and carrier/cell disjointness -/

section Validity

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

omit [DecidableEq Γ] in
/-- Every uniprimitive classical coherent configuration has at least `3` vertices. -/
theorem three_le_card_of_isUniprimitive {c : Γ → Γ → ℕ} (hc : IsCoherent2 c)
    (hu : IsUniprimitive univ c) : 3 ≤ Fintype.card Γ := by
  classical
  by_contra hlt
  refine hu.not_isClique (isClique_iff.mpr fun u _ v _ u' _ v' _ huv hu'v' => ?_)
  have hcard2 : Fintype.card Γ = 2 := by
    have h2 : ({u, v} : Finset Γ).card = 2 := card_pair huv
    have hle' := (card_le_univ ({u, v} : Finset Γ)).trans_eq card_univ
    omega
  have hpair : ({u, v} : Finset Γ) = univ :=
    eq_univ_of_card _ (by rw [card_pair huv, hcard2])
  have hsym : c v u = c u v := by
    have hio := hc.isCoh2On_univ.inValency_eq_outValency hu.homog (mem_univ u) (mem_univ u) (c u v)
    rw [inValency_eq_card_filter, outValency_eq_card_filter] at hio
    have hpos : 0 < (univ.filter fun z : Γ => c z u = c u v).card :=
      hio ▸ card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hwu : c w u = c u v := (mem_filter.mp hw).2
    have hne : w ≠ u := fun e => huv ((hc.diag_iff hwu).mp e)
    have hwuv : w = v := by
      have : w ∈ ({u, v} : Finset Γ) := hpair ▸ mem_univ w
      rcases mem_insert.mp this with rfl | hwv
      · exact absurd rfl hne
      · exact mem_singleton.mp hwv
    exact hwuv ▸ hwu
  have hu'm : u' ∈ ({u, v} : Finset Γ) := hpair ▸ mem_univ u'
  have hv'm : v' ∈ ({u, v} : Finset Γ) := hpair ▸ mem_univ v'
  rcases mem_insert.mp hu'm with rfl | hu'v <;> rcases mem_insert.mp hv'm with rfl | hv'v
  · exact absurd rfl hu'v'
  · rw [mem_singleton.mp hv'v]
  · rw [mem_singleton.mp hu'v, hsym]
  · exact absurd ((mem_singleton.mp hu'v).trans (mem_singleton.mp hv'v).symm) hu'v'

/-- Extending an admissible colored `t`-partition of `B` by color classes of `col` of size at most
`t` outside `B` yields an admissible colored `t`-partition of `univ`. -/
theorem extendPart_valid {B : Finset Γ} {t : ℕ} {col : Γ → ℕ}
    (hcol : ∀ y, y ∉ B → (univ.filter fun z => col z = col y).card ≤ t)
    {p : ColoredPartition Γ ℕ} (hp : IsColoredPartition B t p) :
    IsColoredPartition univ t (extendPart B col p) where
  mem_blk v _ := by
    by_cases hv : v ∈ B
    · simp only [extendPart_blk, hv, ↓reduceIte]
      exact hp.mem_blk v hv
    · simp only [extendPart_blk, hv, ↓reduceIte, mem_filter, mem_univ, and_self, not_false_eq_true]
  blk_sub _ _ := subset_univ _
  blk_eq v _ w hw := by
    by_cases hv : v ∈ B
    · simp only [extendPart_blk, hv, ↓reduceIte] at hw ⊢
      have hwB : w ∈ B := hp.blk_sub v hv hw
      simp only [hwB, ↓reduceIte]
      exact hp.blk_eq v hv w hw
    · simp only [extendPart_blk, hv, ↓reduceIte, mem_filter, mem_univ, true_and] at hw ⊢
      simp only [hw.1, ↓reduceIte, hw.2]
  col_eq v _ w hw := by
    by_cases hv : v ∈ B
    · simp only [extendPart_blk, hv, ↓reduceIte] at hw
      have hwB : w ∈ B := hp.blk_sub v hv hw
      simp only [extendPart_col, hv, hwB, ↓reduceIte, hp.col_eq v hv w hw]
    · simp only [extendPart_blk, hv, ↓reduceIte, mem_filter, mem_univ, true_and] at hw
      simp only [extendPart_col, hv, hw.1, ↓reduceIte, hw.2]
  card_eq v _ w _ h := by
    by_cases hv : v ∈ B <;> by_cases hw : w ∈ B <;>
      simp only [extendPart_col, extendPart_blk, hv, hw, ↓reduceIte] at h ⊢
    · exact hp.card_eq v hv w hw (by omega)
    · omega
    · omega
    · have hc : col v = col w := by omega
      simp only [hc]
  admissible v _ h1 w _ h := by
    by_cases hv : v ∈ B <;> by_cases hw : w ∈ B <;>
      simp only [extendPart_col, extendPart_blk, hv, hw, ↓reduceIte] at h h1
    · exact hp.admissible v hv h1 w hw (by omega)
    · omega
    · omega
    · obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have hva : v ∈ ({a} : Finset Γ) := ha ▸ mem_filter.mpr ⟨mem_univ v, hv, rfl⟩
      have hwa : w ∈ ({a} : Finset Γ) := ha ▸ mem_filter.mpr ⟨mem_univ w, hw, by omega⟩
      exact (mem_singleton.mp hwa).trans (mem_singleton.mp hva).symm
  card_le v _ := by
    by_cases hv : v ∈ B
    · simp only [extendPart_blk, hv, ↓reduceIte]
      exact hp.card_le v hv
    · simp only [extendPart_blk, hv, ↓reduceIte]
      exact (card_le_card fun z hz =>
        mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.2⟩).trans (hcol v hv)

/-- Extending a valid leaf on `B` yields a valid leaf on `univ`. -/
theorem extendOut_valid {B : Finset Γ} {t : ℕ} {col : Γ → ℕ}
    (hcol : ∀ y, y ∉ B → (univ.filter fun z => col z = col y).card ≤ t)
    {o : Option (SplitJohnsonOut Γ)} (ho : ValidOut B t o) :
    ValidOut univ t (extendOut B col o) := by
  rcases o with _ | p | J
  · exact ho
  · exact extendPart_valid hcol ho
  · exact ho.mono (subset_univ B)

omit [DecidableEq Γ] in
private theorem card_filter_add_le {p q : Γ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → ¬ q x) : (univ.filter p).card + (univ.filter q).card ≤ Fintype.card Γ := by
  classical
  exact (card_union_of_disjoint (disjoint_filter.mpr fun x _ hp hq => h x hp hq)).symm.trans_le
    ((card_le_univ _).trans_eq card_univ)

omit [DecidableEq Γ] in
private theorem big_eq {c : Γ → Γ → ℕ} {t : ℕ} (ht : Fintype.card Γ ≤ 2 * t + 1) (x : Γ) {z₀ : Γ}
    (hz₀ : t < (univ.filter fun z => c x z = c x z₀).card) :
    (univ.filter fun y => t < (univ.filter fun z => c x z = c x y).card) =
      univ.filter fun z => c x z = c x z₀ := by
  classical
  ext w
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hw => by_contra fun hne => ?_, fun hw => by simpa only [hw] using hz₀⟩
  have := card_filter_add_le (p := fun z => c x z = c x w) (q := fun z => c x z = c x z₀)
    fun _ h1 h2 => hne (h1.symm.trans h2)
  omega

/-- Every bipartite graph formed by two color classes from a base point `x` and a cross-color
`c z₁ y₁` in a 2-coherent configuration is biregular (every vertex on either side has the same
degree as the representative `z₁` or `{y₁}`). -/
theorem bip_semiregular_of_isCoherent2 {c : Γ → Γ → ℕ} (hc : IsCoherent2 c) (x z₁ y₁ : Γ) :
    let B := univ.filter fun z => c x z = c x z₁
    let V₂ := (univ.filter fun y => c x y = c x y₁).image (singleton : Γ → Finset Γ)
    let A : Γ → Finset Γ → Bool := fun z s => decide (∃ y ∈ s, c z y = c z₁ y₁)
    (∀ z ∈ B, (V₂.filter fun s => A z s).card = (V₂.filter fun s => A z₁ s).card) ∧
      (∀ s ∈ V₂, (B.filter fun z => A z s).card = (B.filter fun z => A z {y₁}).card) := by
  intro B V₂ A
  have hdeg (z : Γ) : (V₂.filter fun s => A z s).card = interNum univ c x z (c x y₁) (c y₁ z₁) := by
    symm
    rw [interNum_eq_card_filter, ← card_image_of_injective _ singleton_injective]
    exact congrArg card <| Finset.ext fun s => by
      simp only [V₂, A, mem_filter, mem_image, mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨y, ⟨hy, h⟩, hsy⟩ =>
          ⟨⟨y, hy, hsy⟩, y, hsy ▸ mem_singleton_self y, hc.transpose_eq h⟩,
        fun ⟨⟨y, hy, hsy⟩, y', hy', h⟩ => ⟨y', ⟨(mem_singleton.mp (hsy ▸ hy')) ▸ hy,
          hc.transpose_eq h⟩, (mem_singleton.mp (hsy ▸ hy')) ▸ hsy⟩⟩
  refine ⟨fun z hz => by
      rw [hdeg z, hdeg z₁]
      exact hc.isCoh2On_univ.interNum_eq (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
        (mem_filter.mp hz).2 _ _,
    fun s hs => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
      have he (y' : Γ) : (B.filter fun z => A z {y'}).card =
          interNum univ c x y' (c x z₁) (c z₁ y₁) := by
        rw [interNum_eq_card_filter]
        exact congrArg card <| Finset.ext fun z => by
          simp only [B, A, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton,
            exists_eq_left]
      rw [he y, he y₁]
      exact hc.isCoh2On_univ.interNum_eq (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
        (mem_filter.mp hy).2 _ _⟩

private theorem main_case_not_complete {c : Γ → Γ → ℕ} {t : ℕ} (hc : IsCoherent2 c)
    (hh : IsHomog univ c) (ht : Fintype.card Γ ≤ 2 * t + 1) {x z₁ y₁ : Γ}
    (hBt : t < (univ.filter fun z => c x z = c x z₁).card) (hzy : c z₁ y₁ ≠ c x z₁) :
    ∃ z ∈ univ.filter fun z => c x z = c x z₁,
      ∃ s ∈ (univ.filter fun y => c x y = c x y₁).image (singleton : Γ → Finset Γ),
        decide (∃ y ∈ s, c z y = c z₁ y₁) = false := by
  by_contra! hno
  have h5 : (univ.filter fun z => c x z = c x z₁).card ≤
      (univ.filter fun z => c z y₁ = c z₁ y₁).card := card_le_card fun z hz =>
    mem_filter.mpr ⟨mem_univ z, by
      simpa only [decide_eq_true_eq, mem_singleton, exists_eq_left] using
        Bool.eq_true_of_not_eq_false
          (hno z hz {y₁} (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ y₁, rfl⟩)))⟩
  have e1 := hc.isCoh2On_univ.inValency_eq_outValency hh (mem_univ y₁) (mem_univ y₁) (c z₁ y₁)
  have e2 := hc.isCoh2On_univ.outValency_eq (mem_univ y₁) (mem_univ x)
    (isHomog_iff.mp hh y₁ (mem_univ _) x (mem_univ _)) (c x z₁)
  have h3 := card_filter_add_le (p := fun w => c y₁ w = c z₁ y₁) (q := fun w => c y₁ w = c x z₁)
    fun _ h1 h2 => hzy (h1.symm.trans h2)
  rw [inValency_eq_card_filter, outValency_eq_card_filter] at e1
  rw [outValency_eq_card_filter, outValency_eq_card_filter] at e2
  omega

private theorem reach_bind_leaf {C O O' : Type*} (f : O → O') {tr : ChoiceTree C O} {o : O'} :
    (tr.bind fun o₀ => .leaf (f o₀)).Reach o → ∃ o₀, tr.Reach o₀ ∧ f o₀ = o := by
  induction tr with
  | leaf o₀ => exact fun hr => ⟨o₀, rfl, hr⟩
  | node S k ih =>
    rintro ⟨ch, hch, hr⟩
    obtain ⟨o₀, ho₀, he⟩ := ih ch hr
    exact ⟨o₀, ⟨ch, hch, ho₀⟩, he⟩

/-- Root-to-bipartite handoff for `sojAt`: whenever a vertex `x` has a color class of size
strictly greater than `t` in a uniprimitive 2-coherent configuration with
`Fintype.card Γ ≤ 2 * t + 1`, the off-big pair set is nonempty and its Cantor-minimum pair
`k` yields a valid bipartite instance `BInv t big V₂ A` with every cell of `V₂` disjoint from
`big` and every color class outside `big` of size at most `t`. -/
theorem sojAt_root_bInv {c : Γ → Γ → ℕ} {t : ℕ} (hc : IsCoherent2 c)
    (hu : IsUniprimitive univ c) (ht : Fintype.card Γ ≤ 2 * t + 1) (x : Γ) {z₀ : Γ}
    (hz₀ : t < (univ.filter fun z => c x z = c x z₀).card) :
    let B := univ.filter fun y => t < (univ.filter fun z => c x z = c x y).card
    let P := ((B ×ˢ univ).filter fun p => c x p.2 ∉ B.image (c x) ∧
      c p.1 p.2 ∉ B.image (c x)).image fun p => Nat.pair (c x p.2) (c p.1 p.2)
    ∃ hP : P.Nonempty,
      let k := Nat.unpair (P.min' hP)
      let V₂ := (univ.filter fun y => c x y = k.1).image (singleton : Γ → Finset Γ)
      let A : Γ → Finset Γ → Bool := fun z s => decide (∃ y ∈ s, c z y = k.2)
      BInv t B V₂ A ∧ (∀ s ∈ V₂, Disjoint s B) ∧
        (∀ y, y ∉ B → (univ.filter fun z => c x z = c x y).card ≤ t) := by
  intro B P
  have hBcls : B = univ.filter fun z => c x z = c x z₀ := big_eq ht x hz₀
  have hAq (a : ℕ) : a ∈ B.image (c x) ↔ a = c x z₀ := by
    rw [hBcls]
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hw, h⟩ => h ▸ hw, fun h => ⟨z₀, rfl, h.symm⟩⟩
  obtain ⟨y₀, -, hy01, hy02⟩ := hu.exists_common hc.isCoh2On_univ (mem_univ x) (mem_univ z₀)
  have hP : P.Nonempty := ⟨Nat.pair (c x y₀) (c z₀ y₀), mem_image.mpr ⟨(z₀, y₀), by
    rw [mem_filter, mem_product, hAq, hAq, hBcls]
    simp only [mem_filter, mem_univ, true_and, and_true]
    exact ⟨hy01, fun h => hy02 (hc.isCoh2On_univ.symm_of_large hu.homog (mem_univ x)
      (by rw [card_univ, outValency_eq_card_filter]; omega) (mem_univ z₀) (mem_univ y₀) h)⟩, rfl⟩⟩
  refine ⟨hP, ?_⟩
  obtain ⟨⟨z₁, y₁⟩, hmem, hpair⟩ := mem_image.mp (min'_mem _ hP)
  obtain ⟨hmem_p, hmem_y, hmem_zy⟩ := mem_filter.mp hmem
  have hxz₁ : c x z₁ = c x z₀ := by
    have hz₁ := (mem_product.mp hmem_p).1
    rw [hBcls, mem_filter] at hz₁
    exact hz₁.2
  have hB1 : B = univ.filter fun z => c x z = c x z₁ := by rw [hBcls, hxz₁]
  have hBmem {y} : y ∈ B ↔ c x y = c x z₁ := by simp [hB1]
  have hy₁ : c x y₁ ≠ c x z₁ := hxz₁ ▸ (hAq _).not.mp hmem_y
  have hzy : c z₁ y₁ ≠ c x z₁ := hxz₁ ▸ (hAq _).not.mp hmem_zy
  have hBt : t < B.card := hBcls ▸ hz₀
  have h3 := three_le_card_of_isUniprimitive hc hu
  have hB2t : B.card ≤ 2 * t := by
    have hxnot : x ∉ B := fun hx => by
      have hsub : B ⊆ {x} := fun z hz => mem_singleton.mpr
        (((hc.diag_iff ((hBmem.mp hz).trans (hBmem.mp hx).symm)).mpr rfl).symm)
      finset_card
    have hsub : insert x B ⊆ univ := subset_univ _
    have hu_card : (univ : Finset Γ).card = Fintype.card Γ := card_univ
    finset_card
  have hcol : ∀ y, y ∉ B → (univ.filter fun z => c x z = c x y).card ≤ t := fun y hy => by
    have := hB1 ▸ card_filter_add_le (p := fun z => c x z = c x y)
      (q := fun z => c x z = c x z₁) fun _ h1 h2 => hy (hBmem.mpr (h1.symm.trans h2))
    omega
  obtain ⟨hdeg1, hdeg2⟩ := bip_semiregular_of_isCoherent2 hc x z₁ y₁
  dsimp only at hpair ⊢
  rw [← hpair, Nat.unpair_pair]
  dsimp only
  refine ⟨⟨fun _ hs => let ⟨y, _, e⟩ := mem_image.mp hs; e ▸ singleton_nonempty y,
    fun _ hs _ hs' hne' => let ⟨_, _, e1⟩ := mem_image.mp hs; let ⟨_, _, e2⟩ := mem_image.mp hs'
      e1 ▸ e2 ▸ disjoint_singleton.mpr fun e => hne' (e1 ▸ e2 ▸ congrArg singleton e),
    card_image_le.trans (hcol y₁ (hy₁ ∘ hBmem.mp)), hB2t, fun z _ => by
      have h2 := two_mul_card_bipTwinClass_le hdeg1 hdeg2
        ⟨z₁, mem_filter.mpr ⟨mem_univ z₁, rfl⟩, {y₁},
          mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ y₁, rfl⟩),
          decide_eq_true_eq.mpr ⟨y₁, mem_singleton_self y₁, rfl⟩⟩
        (main_case_not_complete hc hu.homog ht (hB1 ▸ hBt) hzy) z
      rw [hB1] at hB2t ⊢
      omega⟩,
    fun _ hs => let ⟨y, hy, e⟩ := mem_image.mp hs
      e ▸ disjoint_singleton_left.mpr fun hyB =>
        hy₁ ((mem_filter.mp hy).2.symm.trans (hBmem.mp hyB)),
    hcol⟩

/-- **`sojAt` specification**: under `IsCoherent2 c`, `IsUniprimitive univ c`, and the sharp
threshold `Fintype.card Γ ≤ 2 * t + 1`, `sojAt c t x` is live, produces exclusively valid leaves on
`univ`, has all Johnson ideal-point cells disjoint from their carriers, and has at most
`2 ^ (128 * (Nat.clog 2 (min t (Fintype.card Γ)) + 2) ^ 2)` paths. -/
theorem sojAt_spec {c : Γ → Γ → ℕ} {t : ℕ} (hc : IsCoherent2 c) (hu : IsUniprimitive univ c)
    (ht : Fintype.card Γ ≤ 2 * t + 1) (x : Γ) :
    (sojAt c t x).Live ∧ (sojAt c t x).AllLeaves (ValidOut univ t) ∧
      ((sojAt c t x).AllLeaves fun o =>
        ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, Disjoint a J.carrier) ∧
      (sojAt c t x).count ≤ 2 ^ (128 * (Nat.clog 2 (min t (Fintype.card Γ)) + 2) ^ 2) := by
  rw [sojAt]
  dsimp only
  by_cases hB : (univ.filter fun y => t < (univ.filter fun z => c x z = c x y).card) = ∅
  · rw [ite_eq_left hB]
    exact ⟨trivial, isColoredPartition_ofColoring fun y _ => not_lt.mp fun hlt =>
        notMem_empty y (hB ▸ mem_filter.mpr ⟨mem_univ y, hlt⟩),
      by rw [ChoiceTree.allLeaves_leaf]; rintro _ ⟨⟩, Nat.one_le_two_pow⟩
  rw [ite_eq_right hB]
  obtain ⟨z₀, hz₀⟩ := ne_empty_iff_nonempty.mp hB
  have hz₀' : t < (univ.filter fun z => c x z = c x z₀).card := (mem_filter.mp hz₀).2
  have htlt : t < Fintype.card Γ := hz₀'.trans_le ((card_le_univ _).trans_eq card_univ)
  obtain ⟨hP, hBInv, hDisj, hcol⟩ := sojAt_root_bInv hc hu ht x hz₀'
  rw [dite_eq_left hP, min_eq_left htlt.le]
  obtain ⟨hlive, hcount, hall⟩ := bipartite_split_or_johnson_choiceTree hBInv.cells_ne
    hBInv.cells_disj hBInv.v_le hBInv.v₁_le hBInv.twin_le
  refine ⟨ChoiceTree.live_bind hlive (hall.mono fun _ _ => trivial),
    ChoiceTree.allLeaves_bind (hall.mono fun _ ho => extendOut_valid hcol ho),
    ChoiceTree.allLeaves_iff_reach.mpr fun o ho J hJ a ha => ?_,
    (ChoiceTree.count_bind_le (B := 1) (hall.mono fun _ _ => le_rfl)).trans
      (by simpa only [mul_one] using hcount)⟩
  obtain ⟨o₀, ho₀, rfl⟩ := reach_bind_leaf _ ho
  rcases o₀ with _ | _ | J'
  · cases hJ
  · cases hJ
  · rw [extendOut_inr, Option.some.injEq, Sum.inr.injEq] at hJ
    subst hJ
    exact disjoint_left.mpr fun u hua huJ =>
      let ⟨s, hs, hus⟩ := mem_biUnion.mp
        (ChoiceTree.allLeaves_iff_reach.mp (bsoj_cells_subset t _ _ _) _ ho₀ J' rfl a ha hua)
      disjoint_left.mp (hDisj s hs) hus
        ((ChoiceTree.allLeaves_iff_reach.mp hall _ ho₀).carrier_subset huJ)

/-- **Uniprimitive Split-or-Johnson** ([Babai2017GraphIsomorphism], Section 7; Helfgott-Bajpai-Dona,
Theorem 5.3): for any uniprimitive classical coherent configuration `c` on a finite type `Γ` and
any threshold `t` satisfying the sharp inequality `Fintype.card Γ ≤ 2 * t + 1`, the canonical
choice tree `soj c t` is live, has at most `2 ^ (129 * (Nat.clog 2 (Fintype.card Γ) + 2) ^ 2)`
paths, and every reachable leaf is a valid colored `t`-partition of `Γ` or an embedded Johnson
scheme on strictly more than `t` points. Here `soj` is a `noncomputable` pure-combinatorial
specification; executable `Turing.MultiTapeTM` `ComputableInPolyTime` node expansion lives in
`CslibFrontier/Algorithms/GraphIsomorphism/Babai/SoJ/` (tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`). -/
theorem split_or_johnson {c : Γ → Γ → ℕ} {t : ℕ} (hc : IsCoherent2 c)
    (hu : IsUniprimitive univ c) (ht : Fintype.card Γ ≤ 2 * t + 1) :
    (soj c t).Live ∧ (soj c t).count ≤ 2 ^ (129 * (Nat.clog 2 (Fintype.card Γ) + 2) ^ 2) ∧
      (soj c t).AllLeaves (ValidOut univ t) := by
  have hS := fun x => sojAt_spec hc hu ht x
  have h3 := three_le_card_of_isUniprimitive hc hu
  obtain ⟨x₀⟩ : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  rw [soj]
  refine ⟨⟨⟨_, mem_image_of_mem _ (mem_univ x₀)⟩, fun ch hch => ?_⟩, ?_, fun ch hch => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hch
    exact (hS x).1
  · rw [ChoiceTree.count_node, sum_image fun a _ b _ e => by simpa using e]
    set L := Nat.clog 2 (Fintype.card Γ)
    have hnL : Fintype.card Γ ≤ 2 ^ L := Nat.le_pow_clog one_lt_two _
    have hmL : Nat.clog 2 (min t (Fintype.card Γ)) ≤ L := Nat.clog_mono_right 2 (min_le_right _ _)
    calc ∑ x : Γ, (sojAt c t x).count
        ≤ ∑ _x : Γ, 2 ^ (128 * (Nat.clog 2 (min t (Fintype.card Γ)) + 2) ^ 2) :=
          sum_le_sum fun x _ => (hS x).2.2.2
      _ = Fintype.card Γ * 2 ^ (128 * (Nat.clog 2 (min t (Fintype.card Γ)) + 2) ^ 2) := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ 2 ^ L * 2 ^ (128 * (L + 2) ^ 2) := by
          refine Nat.mul_le_mul hnL (Nat.pow_le_pow_right two_pos ?_)
          have := Nat.pow_le_pow_left (by omega : Nat.clog 2 (min t (Fintype.card Γ)) + 2 ≤ L + 2) 2
          omega
      _ ≤ 2 ^ (129 * (L + 2) ^ 2) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · obtain ⟨x, -, rfl⟩ := mem_image.mp hch
    exact (hS x).2.1

/-- Every reachable Johnson leaf of `soj c t` has all of its ideal-point cells disjoint from its
carrier. -/
theorem soj_johnson_disjoint {c : Γ → Γ → ℕ} {t : ℕ} (hc : IsCoherent2 c)
    (hu : IsUniprimitive univ c) (ht : Fintype.card Γ ≤ 2 * t + 1) :
    (soj c t).AllLeaves fun o =>
      ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, Disjoint a J.carrier := by
  rw [soj]
  intro ch hch
  obtain ⟨x, -, rfl⟩ := mem_image.mp hch
  exact (sojAt_spec hc hu ht x).2.2.1

end Validity

/-! ### Small-graph positive, sharpness-boundary, and equivariance witnesses -/

section Witnesses

private example :
    let c : Fin 3 → Fin 3 → ℕ := fun x y => (y - x).val
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    (soj c 1).Live ∧ (soj c 1).AllLeaves (ValidOut univ 1) ∧
      (soj c 3).Live ∧ (soj c 3).AllLeaves (ValidOut univ 3) ∧
      soj (relab2 σ c) 1 = (soj c 1).act σ := by
  intro c σ
  have hc : IsCoherent2 c := IsCoherent2.of_card_filter
    (fun {x y x' y'} h => by
      have hz (a b : Fin 3) : c a b = 0 ↔ a = b := by
        simp only [c, Fin.val_eq_zero_iff, sub_eq_zero]
        exact eq_comm
      rw [← hz x y, h, hz x' y'])
    (fun {x y x' y'} h => by
      have hsub : y - x = y' - x' := Fin.ext h
      change (x - y).val = (x' - y').val
      rw [← neg_sub y x, ← neg_sub y' x', hsub])
    (fun _ => by simp [c])
    (fun _ => by simp [c])
    (fun {x y x' y'} h r s => by
      have hsub : y - x = y' - x' := Fin.ext h
      refine card_equiv (Equiv.addRight (x' - x)) fun z => ?_
      simp only [mem_filter, mem_univ, true_and, c, Equiv.coe_addRight]
      have h1 : z + (x' - x) - x' = z - x := by abel
      have h2 : y' - (z + (x' - x)) = y - z := by
        calc y' - (z + (x' - x)) = (y' - x') + (x - z) := by abel
          _ = (y - x) + (x - z) := by rw [hsub]
          _ = y - z := by abel
      rw [h1, h2])
  have hu : IsUniprimitive (univ : Finset (Fin 3)) c := by
    refine ⟨⟨isHomog_iff.mpr fun _ _ _ _ => by simp [c],
        fun {u v} _ _ huv x _ y _ => ?_⟩, fun hcl => ?_⟩
    · by_cases hxy : x = y
      · exact hxy ▸ .refl
      · refine .single (colorAdj_iff.mpr ⟨mem_univ x, mem_univ y, ?_⟩)
        have hne1 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
        have hne2 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have h3 : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a = b ∨ -a = b := by decide
        rcases h3 (y - x) (v - u) hne2 hne1 with e | e
        · exact Or.inl (congrArg Fin.val e)
        · exact Or.inr (congrArg Fin.val (by simpa [neg_sub] using e))
    · have h := isClique_iff.mp hcl 0 (mem_univ 0) 1 (mem_univ 1) 1 (mem_univ 1) 0 (mem_univ 0)
        (by decide) (by decide)
      revert h
      decide
  have h1 := split_or_johnson (t := 1) hc hu (by decide)
  have h3 := split_or_johnson (t := 3) hc hu (by decide)
  exact ⟨h1.1, h1.2.2, h3.1, h3.2.2, split_or_johnson_relabel σ c 1⟩

private theorem isCoherent2_c5 :
    let c : Fin 5 → Fin 5 → ℕ := fun x y => min (y - x).val (x - y).val
    IsCoherent2 c ∧ IsUniprimitive (univ : Finset (Fin 5)) c := by
  intro c
  have hsym (a b : Fin 5) : c a b = c b a := min_comm _ _
  have hc : IsCoherent2 c := IsCoherent2.of_card_filter
    (fun {x y x' y'} h => by
      have hz (a b : Fin 5) : c a b = 0 ↔ a = b := by
        simp only [c, Nat.min_eq_zero_iff, Fin.val_eq_zero_iff, sub_eq_zero]
        exact ⟨fun h' => h'.elim Eq.symm id, fun h' => Or.inr h'⟩
      rw [← hz x y, h, hz x' y'])
    (fun {x y x' y'} h => by rw [hsym y x, hsym y' x', h])
    (fun _ => by simp [c])
    (fun _ => by simp [c])
    (fun {x y x' y'} h r s => by
      have hrot (k a b : Fin 5) : c (a + k) (b + k) = c a b := by
        simp only [c, add_sub_add_right_eq_sub]
      have hneg (a b : Fin 5) : c (-a) (-b) = c a b := by
        simp only [c, neg_sub_neg, min_comm]
      have hcase : y - x = y' - x' ∨ y - x = -(y' - x') := by
        have h5 : ∀ a b : Fin 5, min a.val (-a).val = min b.val (-b).val → a = b ∨ a = -b := by
          decide
        simpa only [neg_sub] using h5 (y - x) (y' - x') (by simpa only [c, neg_sub] using h)
      rcases hcase with hsub | hsub
      · refine card_equiv (Equiv.addRight (x' - x)) fun z => ?_
        simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
        have h1 : x' = x + (x' - x) := by abel
        have h2 : y' = y + (x' - x) := by
          calc y' = x' + (y' - x') := by abel
            _ = x' + (y - x) := by rw [← hsub]
            _ = y + (x' - x) := by abel
        rw [← hrot (x' - x) x z, ← hrot (x' - x) z y, ← h1, ← h2]
      · let π : Equiv.Perm (Fin 5) := (Equiv.neg (Fin 5)).trans (Equiv.addRight (x' + x))
        have hπ (a b : Fin 5) : c (π a) (π b) = c a b := by
          simp only [π, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, hrot, hneg]
        have hπx : π x = x' := by
          simp only [π, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
          abel
        have hπy : π y = y' := by
          simp only [π, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
          calc -y + (x' + x) = x' - (y - x) := by abel
            _ = x' - -(y' - x') := by rw [hsub]
            _ = y' := by abel
        refine card_equiv π fun z => ?_
        simp only [mem_filter, mem_univ, true_and]
        rw [← hπx, ← hπy, hπ, hπ])
  refine ⟨hc, ⟨isHomog_iff.mpr fun _ _ _ _ => by simp [c],
      fun {u v} _ _ huv x _ y _ => ?_⟩, fun hcl => ?_⟩
  · have hstep (a : Fin 5) : ColorAdj univ c (c u v) a (a + (v - u)) :=
      colorAdj_iff.mpr ⟨mem_univ _, mem_univ _, Or.inl (by simp [c])⟩
    have hreach (k : ℕ) : Relation.ReflTransGen (ColorAdj univ c (c u v)) x (x + k • (v - u)) := by
      induction k with
      | zero => simpa using .refl
      | succ k ih =>
        refine ih.tail ?_
        simpa only [succ_nsmul, add_assoc] using hstep (x + k • (v - u))
    have hex : ∀ d w : Fin 5, d ≠ 0 → ∃ k : Fin 5, k.val • d = w := by decide
    obtain ⟨k, hk⟩ := hex (v - u) (y - x) (sub_ne_zero.mpr huv.symm)
    simpa [hk] using hreach k.val
  · have h := isClique_iff.mp hcl 0 (mem_univ 0) 1 (mem_univ 1) 0 (mem_univ 0) 2 (mem_univ 2)
      (by decide) (by decide)
    revert h
    decide

private example :
    let c : Fin 5 → Fin 5 → ℕ := fun x y => min (y - x).val (x - y).val
    (soj c 2).Live ∧ (soj c 2).AllLeaves (ValidOut univ 2) ∧
      (soj c 1).Reach none ∧ ¬ (soj c 1).AllLeaves (ValidOut univ 1) := by
  intro c
  obtain ⟨hc, hu⟩ := isCoherent2_c5
  have h2 := split_or_johnson (t := 2) hc hu (by decide)
  have hreach : (soj c 1).Reach none := by
    rw [soj, ChoiceTree.reach_node]
    refine ⟨⟨[.inl 0]⟩, mem_image_of_mem _ (mem_univ 0), ?_⟩
    change (sojAt c 1 0).Reach none
    rw [sojAt]
    dsimp only
    have hB : (univ.filter fun y : Fin 5 =>
        1 < (univ.filter fun z : Fin 5 => c 0 z = c 0 y).card) ≠ ∅ := by decide
    rw [ite_eq_right hB]
    have hP : ¬ ((((univ.filter fun y : Fin 5 =>
        1 < (univ.filter fun z : Fin 5 => c 0 z = c 0 y).card) ×ˢ univ).filter fun p =>
        c 0 p.2 ∉ (univ.filter fun y : Fin 5 =>
          1 < (univ.filter fun z : Fin 5 => c 0 z = c 0 y).card).image (c 0) ∧
        c p.1 p.2 ∉ (univ.filter fun y : Fin 5 =>
          1 < (univ.filter fun z : Fin 5 => c 0 z = c 0 y).card).image (c 0)).image
        fun p => Nat.pair (c 0 p.2) (c p.1 p.2)).Nonempty := by decide
    rw [dite_eq_right hP]
    rfl
  exact ⟨h2.1, h2.2.2, hreach, fun h => ChoiceTree.allLeaves_iff_reach.mp h none hreach⟩

private example :
    let c := johnsonColor 5 2
    let x₀ : JohnsonVertex 5 2 := ⟨{0, 1}, by decide⟩
    let σ : Equiv.Perm (JohnsonVertex 5 2) := Equiv.swap x₀ ⟨{0, 2}, by decide⟩
    (univ.filter fun y : JohnsonVertex 5 2 =>
      5 < (univ.filter fun z => c x₀ z = c x₀ y).card).card = 6 ∧
    (soj c 5).Live ∧
    (soj c 5).count ≤ 2 ^ (129 * (Nat.clog 2 (Fintype.card (JohnsonVertex 5 2)) + 2) ^ 2) ∧
    (soj c 5).AllLeaves (ValidOut univ 5) ∧
    ((soj c 5).AllLeaves fun o =>
      ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, Disjoint a J.carrier) ∧
    soj (relab2 σ c) 5 = (soj c 5).act σ := by
  intro c x₀ σ
  have hc : IsCoherent2 c := isCoherent2_johnsonColor 5 2
  have hu : IsUniprimitive (univ : Finset (JohnsonVertex 5 2)) c :=
    isUniprimitive_johnsonColor (by decide) (by decide) (by decide)
  have hcard : Fintype.card (JohnsonVertex 5 2) = 10 := by
    simp only [JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin]
    decide
  have hbig : (univ.filter fun y : JohnsonVertex 5 2 =>
      5 < (univ.filter fun z => c x₀ z = c x₀ y).card).card = 6 := by
    have hval (z : JohnsonVertex 5 2) : c x₀ z = (x₀.val \ z.val).card :=
      johnsonColor_eq_card_sdiff x₀ z
    simp only [hval]
    have hdeg1 : (univ.filter fun z : JohnsonVertex 5 2 => (x₀.val \ z.val).card = 1).card = 6 := by
      decide
    have hdeg0 : (univ.filter fun z : JohnsonVertex 5 2 => (x₀.val \ z.val).card = 0).card = 1 := by
      decide
    have hdeg2 : (univ.filter fun z : JohnsonVertex 5 2 => (x₀.val \ z.val).card = 2).card = 3 := by
      decide
    have heq : (univ.filter fun y : JohnsonVertex 5 2 =>
        5 < (univ.filter fun z : JohnsonVertex 5 2 =>
          (x₀.val \ z.val).card = (x₀.val \ y.val).card).card) =
        univ.filter fun z : JohnsonVertex 5 2 => (x₀.val \ z.val).card = 1 := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      have hle : (x₀.val \ y.val).card ≤ 2 := (card_le_card sdiff_subset).trans_eq x₀.property
      have h012 : (x₀.val \ y.val).card = 0 ∨ (x₀.val \ y.val).card = 1 ∨
          (x₀.val \ y.val).card = 2 := by omega
      rcases h012 with h | h | h
      · rw [h, hdeg0]; decide
      · rw [h, hdeg1]; decide
      · rw [h, hdeg2]; decide
    rw [heq, hdeg1]
  have hsoj := split_or_johnson (t := 5) hc hu (by omega)
  have hdisj := soj_johnson_disjoint (t := 5) hc hu (by omega)
  exact ⟨hbig, hsoj.1, hsoj.2.1, hsoj.2.2, hdisj, split_or_johnson_relabel σ c 5⟩

end Witnesses

end Cslib.Combinatorics.SplitOrJohnson
