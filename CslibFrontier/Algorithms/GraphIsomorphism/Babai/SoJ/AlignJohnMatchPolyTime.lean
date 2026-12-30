/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.AlignPartPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Colored Johnson Embedding Structures and Matching Permutations

Concrete structures, framed `Turing.MultiTapeTM` encodings, representation invariants, and the
certified matching-permutation builder (`cjohnMatchPerm`) for trimmed and colored Johnson
embeddings produced by Babai's Split-or-Johnson recursion ([Babai2017GraphIsomorphism], Section 7;
tracking issue `https://github.com/cslib-community/cslib-frontier/issues/23324`):

* **`ColoredCellJohnson` & `ColoredJohnsonData`:** pairs a trimmed `CellJohnson` embedding
  (`SoJJohnsonData`) with a coloring of vertices outside `carrier ∪ ⋃ cells`, equipped with its
  natural `Equiv.Perm` `MulAction` and framed encoding `encColoredJohnsonData`.
* **`JohnsonDataValid` & `CJohnMatchHyp`:** concrete representation invariant for `SoJJohnsonData`
  and bundled matching invariant for assembling cell-and-rest bijections.
* **Matching permutation builder (`cjohnMatchPerm`):** lifts a cell-index bijection `cmap` and
  rest-point bijection `(restSrc, restDst)` to a concrete `FinPerm` by inducing the carrier
  bijection via `cellIdx` (`cjohnCarrierImg`), certified `ComputableInPolyTime`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.ColoredCellJohnson`, `ColoredJohnsonData`,
  `encColoredJohnsonData`, `ColoredJohnsonData.toColoredCellJohnsonAt`, `JohnsonDataValid`:
  semantic and concrete colored trimmed Johnson structures and representation invariant.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.natListSetEq`, `cjohnRest`, `cjohnCarrierImg`,
  `cjohnMatchPerm`, `cjohnFirstCell`, `cjohnCellSwapMap`: executable matching helpers.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.CJohnMatchHyp`: bundled matching invariant for
  `cjohnMatchPerm`.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.cjohnMatchPerm_valid`,
  `cjohnMatchPerm_smul_cell`, `cjohnMatchPerm_apply_carrier`, `cjohnMatchPerm_fix_rest`,
  `cjohnMatchPerm_smul`: exact algebraic specification of `cjohnMatchPerm`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.computableInPolyTime_cjohnMatchPerm`,
  `computableInPolyTime_cjohnRest`, `computableInPolyTime_cjohnFirstCell`,
  `computableInPolyTime_cjohnCellSwapMap`: native `Turing.MultiTapeTM` `ComputableInPolyTime`
  certificates.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [JohnOps.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Align/JohnOps.lean)
  and
  [CJohnOps.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Main/CJohnOps.lean).
  Modified per Apache-2.0 Section 4(b): replaced `Array`/PHOAS cost-language programs with native
  `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over `PermRep.FinPerm` and
  `SoJJohnsonData`, and unified permutation assembly via `cjohnMatchPerm` and `permFromLists`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai
open scoped Pointwise

/-! ### 1. Semantic and concrete colored trimmed Johnson structures -/

/-- A trimmed Johnson embedding paired with a coloring of vertices (active on points outside
`carrier ∪ ⋃ cells`). -/
@[ext] structure ColoredCellJohnson (Γ : Type*) where
  /-- Underlying `CellJohnson` embedding. -/
  emb : CellJohnson Γ
  /-- Point coloring (active on points outside `carrier ∪ ⋃ cells`). -/
  col : Γ → ℕ

instance {Γ : Type*} [DecidableEq Γ] : MulAction (Equiv.Perm Γ) (ColoredCellJohnson Γ) where
  smul σ c := ⟨σ • c.emb, fun x => c.col (σ⁻¹ x)⟩
  one_smul c := by
    change ColoredCellJohnson.mk _ _ = c
    simp only [inv_one, one_smul]
    rfl
  mul_smul σ τ c := by
    change ColoredCellJohnson.mk _ _ =
      ColoredCellJohnson.mk (σ • τ • c.emb) (fun x => c.col (τ⁻¹ (σ⁻¹ x)))
    simp only [mul_inv_rev, mul_smul, Equiv.Perm.mul_apply]

/-- Action equation on the `emb` field of `ColoredCellJohnson`. -/
@[simp, scoped grind =] theorem smul_coloredCellJohnson_emb {Γ : Type*} [DecidableEq Γ]
    (σ : Equiv.Perm Γ) (c : ColoredCellJohnson Γ) : (σ • c).emb = σ • c.emb := rfl

/-- Action equation on the `col` field of `ColoredCellJohnson`. -/
@[simp, scoped grind =] theorem smul_coloredCellJohnson_col {Γ : Type*} [DecidableEq Γ]
    (σ : Equiv.Perm Γ) (c : ColoredCellJohnson Γ) (x : Γ) : (σ • c).col x = c.col (σ⁻¹ x) := rfl

/-- Characterization of the permutation action on `ColoredCellJohnson`. -/
theorem smul_coloredCellJohnson_eq_iff {Γ : Type*} [DecidableEq Γ]
    (σ : Equiv.Perm Γ) (c₁ c₂ : ColoredCellJohnson Γ) :
    σ • c₁ = c₂ ↔
      σ • c₁.emb.carrier = c₂.emb.carrier ∧ σ • c₁.emb.cells = c₂.emb.cells ∧
      c₁.emb.subsetSize = c₂.emb.subsetSize ∧
      (∀ v, c₂.emb.embed (σ v) = σ • c₁.emb.embed v) ∧
      (∀ x, c₂.col (σ x) = c₁.col x) := by
  constructor
  · rintro rfl
    refine ⟨rfl, rfl, rfl, fun v => ?_, fun x => ?_⟩
    · simp only [smul_coloredCellJohnson_emb, CellJohnson.smul_embed, Equiv.Perm.smul_def,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · simp only [smul_coloredCellJohnson_col, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]
  · rintro ⟨hV, hΛ, hs, hf, hcol⟩
    refine ColoredCellJohnson.ext (CellJohnson.ext hV hΛ hs (funext fun x => ?_))
      (funext fun x => ?_)
    · have h := hf (σ⁻¹ x)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.symm
    · have h := hcol (σ⁻¹ x)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.symm

/-- Concrete trimmed Johnson embedding paired with colors on the remaining vertices. -/
@[ext] structure ColoredJohnsonData where
  /-- Concrete trimmed `CellJohnson` data (`SoJJohnsonData`). -/
  emb : SoJJohnsonData
  /-- Colors of points outside `carrier ∪ ⋃ cells` (shifted by `+ 1` on decoding). -/
  restColors : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ColoredJohnsonData`. -/
enc_structure encColoredJohnsonData : ColoredJohnsonData where
  emb : encSoJJohnsonData,
  restColors : (encList encUnary)

attribute [fun_prop] encColoredJohnsonData_emb_polyTime encColoredJohnsonData_restColors_polyTime
  encColoredJohnsonData_mk_polyTime

/-- Decode `ColoredJohnsonData` at degree `m`: color `0` on `carrier ∪ ⋃ cells` and
`restColors[u] + 1` on remaining points. -/
@[expose] def ColoredJohnsonData.toColoredCellJohnsonAt (m : ℕ) (e : ColoredJohnsonData) :
    ColoredCellJohnson (Fin m) where
  emb := e.emb.toCellJohnsonAt m
  col x :=
    if x ∈ setOf m e.emb.carrier ∨ ∃ A ∈ famOf m e.emb.cells, x ∈ A then 0
    else e.restColors.getD x.val 0 + 1

/-- List-level set equality on `List ℕ`. -/
@[expose] def natListSetEq (xs ys : List ℕ) : Bool :=
  (xs.all fun a => decide (a ∈ ys)) && (ys.all fun b => decide (b ∈ xs))

/-- `natListSetEq` decides equality of underlying `Finset ℕ`s. -/
@[simp, scoped grind =] theorem natListSetEq_eq_true_iff (xs ys : List ℕ) :
    natListSetEq xs ys = true ↔ xs.toFinset = ys.toFinset := by
  simp only [natListSetEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    List.mem_toFinset]
  exact ⟨fun ⟨h1, h2⟩ a => ⟨h1 a, h2 a⟩,
    fun h => ⟨fun a ha => (h a).mp ha, fun a ha => (h a).mpr ha⟩⟩

/-- Remaining vertices in `[0, m)` outside `carrier ∪ ⋃ cells`. -/
@[expose] def cjohnRest (m : ℕ) (e : ColoredJohnsonData) : List ℕ :=
  (List.range m).filter fun u =>
    !(decide (u ∈ e.emb.carrier)) && e.emb.cells.all fun c => !(decide (u ∈ c))

/-- Induced carrier image of `v ∈ e₁.emb.carrier` in `e₂.emb.carrier` under cell map `cmap`. -/
@[expose] def cjohnCarrierImg (e₁ e₂ : ColoredJohnsonData) (cmap : List ℕ) (v : ℕ) : ℕ :=
  let img := (e₁.emb.cellIdx.getD v []).map fun i => cmap.getD i 0
  (e₂.emb.carrier.find? fun w => natListSetEq img (e₂.emb.cellIdx.getD w [])).getD 0

/-- Build a permutation matching `e₁` to `e₂` from a cell-index bijection `cmap` and matching
rest-point lists `restSrc`, `restDst`, inducing the bijection on `carrier` via `cellIdx`. -/
@[expose] def cjohnMatchPerm (m : ℕ) (e₁ e₂ : ColoredJohnsonData)
    (cmap restSrc restDst : List ℕ) : FinPerm :=
  let k := e₁.emb.cells.length
  let srcCells := (List.range k).flatMap fun i => e₁.emb.cells.getD i []
  let dstCells := (List.range k).flatMap fun i => e₂.emb.cells.getD (cmap.getD i 0) []
  let dstCarrier := e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap)
  permFromLists m (srcCells ++ e₁.emb.carrier ++ restSrc) (dstCells ++ dstCarrier ++ restDst)

/-- First cell index of the same size as cell `i`. -/
@[expose] def cjohnFirstCell (e : ColoredJohnsonData) (i : ℕ) : ℕ :=
  let sz := (e.emb.cells.getD i []).length
  ((List.range e.emb.cells.length).find? fun j =>
    decide ((e.emb.cells.getD j []).length = sz)).getD i

/-- Cell-index transposition swapping `i₀` and `i` on `Fin k`. -/
@[expose] def cjohnCellSwapMap (k i₀ i : ℕ) : List ℕ :=
  (List.range k).map fun t => if decide (t = i₀) then i else if decide (t = i) then i₀ else t

/-- Degree of `cjohnMatchPerm` is `m`. -/
@[simp, scoped grind =] theorem cjohnMatchPerm_deg (m : ℕ) (e₁ e₂ : ColoredJohnsonData)
    (cmap rs rd : List ℕ) : (cjohnMatchPerm m e₁ e₂ cmap rs rd).deg = m := rfl

/-- Representation invariant for a trimmed Johnson embedding `SoJJohnsonData` on `Fin m`. -/
structure JohnsonDataValid (m : ℕ) (J : SoJJohnsonData) : Prop where
  /-- Carrier list has no duplicates. -/
  carrier_nodup : J.carrier.Nodup
  /-- Carrier entries lie below `m`. -/
  carrier_lt : ∀ v ∈ J.carrier, v < m
  /-- Every cell list is nonempty, duplicate-free, and lies below `m`. -/
  cells_valid : ∀ i < J.cells.length,
    J.cells.getD i [] ≠ [] ∧ (J.cells.getD i []).Nodup ∧ ∀ u ∈ J.cells.getD i [], u < m
  /-- Distinct cells are pairwise disjoint. -/
  cells_disj : ∀ i < J.cells.length, ∀ j < J.cells.length, i ≠ j →
    List.Disjoint (J.cells.getD i []) (J.cells.getD j [])
  /-- Carrier is disjoint from every cell. -/
  carrier_disj : ∀ v ∈ J.carrier, ∀ i < J.cells.length, v ∉ J.cells.getD i []
  /-- Embedding is trimmed outside `carrier`. -/
  embed_trimmed : ∀ v < m, v ∉ J.carrier → J.cellIdx.getD v [] = []
  /-- Every cell index in `cellIdx[v]` lies below `J.cells.length`. -/
  embed_lt : ∀ v ∈ J.carrier, ∀ i ∈ J.cellIdx.getD v [], i < J.cells.length
  /-- On `carrier`, `cellIdx` has cardinality `subsetSize`. -/
  embed_card : ∀ v ∈ J.carrier, (J.cellIdx.getD v []).toFinset.card = J.subsetSize
  /-- `cellIdx` is injective on `carrier`. -/
  embed_inj : ∀ v ∈ J.carrier, ∀ w ∈ J.carrier,
    (J.cellIdx.getD v []).toFinset = (J.cellIdx.getD w []).toFinset → v = w
  /-- `cellIdx` surjects onto all `subsetSize`-subsets of `[0, cells.length)`. -/
  embed_surj : ∀ S : Finset ℕ, S ⊆ Finset.range J.cells.length → S.card = J.subsetSize →
    ∃ v ∈ J.carrier, (J.cellIdx.getD v []).toFinset = S

/-- Distinct cells in a valid `SoJJohnsonData` decode to distinct finsets. -/
theorem johnsonDataValid_cells_nodup {m : ℕ} {J : SoJJohnsonData}
    (hJ : JohnsonDataValid m J) : (J.cells.map (setOf m)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hi : i.val < J.cells.length := by simpa using i.isLt
  have hj : j.val < J.cells.length := by simpa using j.isLt
  obtain ⟨hne_c, _, hlt_c⟩ := hJ.cells_valid i.val hi
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne_c
  have hum : u < m := hlt_c u hu
  have hin : (⟨u, hum⟩ : Fin m) ∈ setOf m (J.cells.getD j.val []) := by
    have hset : setOf m (J.cells.getD i.val []) = setOf m (J.cells.getD j.val []) := by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      simpa only [List.getElem_map] using hij
    exact hset ▸ mem_setOf.mpr hu
  exact hJ.cells_disj i.val hi j.val hj (fun h => hne (Fin.ext h)) hu (mem_setOf.mp hin)

/-- Membership in `cjohnRest m e` characterizes points `< m` outside `carrier ∪ ⋃ cells`. -/
theorem mem_cjohnRest_iff {m : ℕ} {e : ColoredJohnsonData} {u : ℕ} (hu : u < m) :
    u ∈ cjohnRest m e ↔
      (⟨u, hu⟩ : Fin m) ∉ setOf m e.emb.carrier ∧
        ∀ A ∈ famOf m e.emb.cells, (⟨u, hu⟩ : Fin m) ∉ A := by
  simp only [cjohnRest, List.mem_filter, List.mem_range, hu, true_and, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, mem_setOf, mem_famOf]
  exact and_congr_right fun _ =>
    ⟨fun h A ⟨c, hc, hA⟩ => hA ▸ fun h' => h c hc (mem_setOf.mp h'),
     fun h c hc h' => h (setOf m c) ⟨c, hc, rfl⟩ (mem_setOf.mpr h')⟩

/-! ### 2. Bundled matching invariant and `cjohnMatchPerm` specification -/

/-- Bundled validity hypotheses for assembling a matching permutation via `cjohnMatchPerm`. -/
structure CJohnMatchHyp (m : ℕ) (e₁ e₂ : ColoredJohnsonData)
    (cmap restSrc restDst : List ℕ) : Prop where
  /-- Source Johnson embedding is valid. -/
  valid₁ : JohnsonDataValid m e₁.emb
  /-- Target Johnson embedding is valid. -/
  valid₂ : JohnsonDataValid m e₂.emb
  /-- Subset sizes agree. -/
  subsetSize_eq : e₁.emb.subsetSize = e₂.emb.subsetSize
  /-- Cell counts agree. -/
  cells_length_eq : e₁.emb.cells.length = e₂.emb.cells.length
  /-- `cmap` has length equal to the number of cells. -/
  cmap_length : cmap.length = e₁.emb.cells.length
  /-- `cmap` is duplicate-free. -/
  cmap_nodup : cmap.Nodup
  /-- Every entry of `cmap` is a valid target cell index. -/
  cmap_lt : ∀ j ∈ cmap, j < e₂.emb.cells.length
  /-- `cmap` preserves cell sizes. -/
  cell_size_eq : ∀ i < e₁.emb.cells.length,
    (e₁.emb.cells.getD i []).length = (e₂.emb.cells.getD (cmap.getD i 0) []).length
  /-- Source rest-point list is duplicate-free. -/
  restSrc_nodup : restSrc.Nodup
  /-- Target rest-point list is duplicate-free. -/
  restDst_nodup : restDst.Nodup
  /-- Rest-point lists have equal length. -/
  rest_length_eq : restSrc.length = restDst.length
  /-- Source rest-point list lies in `cjohnRest m e₁`. -/
  restSrc_sub : ∀ u ∈ restSrc, ∃ _ : u < m, u ∈ cjohnRest m e₁
  /-- Target rest-point list lies in `cjohnRest m e₂`. -/
  restDst_sub : ∀ u ∈ restDst, ∃ _ : u < m, u ∈ cjohnRest m e₂
  /-- Unmoved source rest points are fixed with equal color. -/
  rest_fixed₁ : ∀ u < m, u ∈ cjohnRest m e₁ → u ∉ restSrc →
    u ∈ cjohnRest m e₂ ∧ u ∉ restDst ∧ e₁.restColors.getD u 0 = e₂.restColors.getD u 0
  /-- Unmoved target rest points are unmoved source rest points. -/
  rest_fixed₂ : ∀ u < m, u ∈ cjohnRest m e₂ → u ∉ restDst → u ∈ cjohnRest m e₁ ∧ u ∉ restSrc
  /-- Moved rest points preserve `restColors`. -/
  rest_color_eq : ∀ i (hi : i < restSrc.length),
    e₁.restColors.getD restSrc[i] 0 = e₂.restColors.getD (restDst[i]'(by omega)) 0

namespace CJohnMatchHyp

variable {m : ℕ} {e₁ e₂ : ColoredJohnsonData} {cmap restSrc restDst : List ℕ}

private theorem cmap_getD_lt (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) {i : ℕ}
    (hi : i < e₁.emb.cells.length) : cmap.getD i 0 < e₂.emb.cells.length := by
  have hi' : i < cmap.length := h.cmap_length.symm ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact h.cmap_lt _ (List.getElem_mem hi')

private theorem cmap_inj (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) {i₁ i₂ : ℕ}
    (h1 : i₁ < e₁.emb.cells.length) (h2 : i₂ < e₁.emb.cells.length)
    (heq : cmap.getD i₁ 0 = cmap.getD i₂ 0) : i₁ = i₂ := by
  rw [List.getD_eq_getElem _ _ (h.cmap_length.symm ▸ h1),
    List.getD_eq_getElem _ _ (h.cmap_length.symm ▸ h2)] at heq
  exact (List.Nodup.getElem_inj_iff h.cmap_nodup).mp heq

private theorem cmap_surj (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) {j : ℕ}
    (hj : j < e₂.emb.cells.length) : ∃ i < e₁.emb.cells.length, cmap.getD i 0 = j := by
  have heq : cmap.toFinset = Finset.range e₂.emb.cells.length :=
    Finset.eq_of_subset_of_card_le
      (fun a ha => Finset.mem_range.mpr (h.cmap_lt a (List.mem_toFinset.mp ha)))
      (by
        rw [List.toFinset_card_of_nodup h.cmap_nodup, Finset.card_range, h.cmap_length,
          h.cells_length_eq])
  have hmem : j ∈ cmap := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr hj)
  obtain ⟨i, hi, hij⟩ := List.getElem_of_mem hmem
  exact ⟨i, h.cmap_length ▸ hi, by rw [List.getD_eq_getElem _ _ hi, hij]⟩

/-- `cjohnCarrierImg` lands in `e₂.emb.carrier` with the exact mapped cell-index set. -/
theorem carrierImg_spec (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) {v : ℕ}
    (hv : v ∈ e₁.emb.carrier) :
    cjohnCarrierImg e₁ e₂ cmap v ∈ e₂.emb.carrier ∧
      (e₂.emb.cellIdx.getD (cjohnCarrierImg e₁ e₂ cmap v) []).toFinset =
        ((e₁.emb.cellIdx.getD v []).map fun i => cmap.getD i 0).toFinset := by
  set img := (e₁.emb.cellIdx.getD v []).map fun i => cmap.getD i 0
  have hsub : img.toFinset ⊆ Finset.range e₂.emb.cells.length := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact Finset.mem_range.mpr (h.cmap_getD_lt (h.valid₁.embed_lt v hv i hi))
  have hcard : img.toFinset.card = e₂.emb.subsetSize := by
    have himg : img.toFinset =
        (e₁.emb.cellIdx.getD v []).toFinset.image (fun i => cmap.getD i 0) := by
      ext j
      simp [img]
    rw [himg, Finset.card_image_of_injOn (fun a ha b hb heq =>
      h.cmap_inj (h.valid₁.embed_lt v hv a (List.mem_toFinset.mp ha))
        (h.valid₁.embed_lt v hv b (List.mem_toFinset.mp hb)) heq),
      h.valid₁.embed_card v hv, h.subsetSize_eq]
  obtain ⟨w₀, hw₀, hweq⟩ := h.valid₂.embed_surj img.toFinset hsub hcard
  have hex : ∃ w ∈ e₂.emb.carrier, natListSetEq img (e₂.emb.cellIdx.getD w []) = true :=
    ⟨w₀, hw₀, (natListSetEq_eq_true_iff _ _).mpr hweq.symm⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hfw : cjohnCarrierImg e₁ e₂ cmap v = w := by
    dsimp only [cjohnCarrierImg]
    rw [hw]
    rfl
  have hsome := List.find?_some hw
  exact ⟨hfw ▸ List.mem_of_find?_eq_some hw,
    hfw ▸ ((natListSetEq_eq_true_iff _ _).mp hsome).symm⟩

/-- `cjohnCarrierImg` is injective on `e₁.emb.carrier`. -/
theorem carrierImg_inj (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) {v₁ v₂ : ℕ}
    (h1v : v₁ ∈ e₁.emb.carrier) (h2v : v₂ ∈ e₁.emb.carrier)
    (heq : cjohnCarrierImg e₁ e₂ cmap v₁ = cjohnCarrierImg e₁ e₂ cmap v₂) : v₁ = v₂ := by
  have himg : ((e₁.emb.cellIdx.getD v₁ []).map fun i => cmap.getD i 0).toFinset =
      ((e₁.emb.cellIdx.getD v₂ []).map fun i => cmap.getD i 0).toFinset :=
    (h.carrierImg_spec h1v).2.symm.trans (heq ▸ (h.carrierImg_spec h2v).2)
  refine h.valid₁.embed_inj v₁ h1v v₂ h2v (Finset.ext fun a => ?_)
  have hiff := congrArg (fun S => cmap.getD a 0 ∈ S) himg
  simp only [List.mem_toFinset, List.mem_map] at hiff ⊢
  constructor
  · intro ha
    obtain ⟨b, hb, hba⟩ := hiff.mp ⟨a, ha, rfl⟩
    exact h.cmap_inj (h.valid₁.embed_lt v₂ h2v b hb) (h.valid₁.embed_lt v₁ h1v a ha) hba ▸ hb
  · intro ha
    obtain ⟨b, hb, hba⟩ := hiff.mpr ⟨a, ha, rfl⟩
    exact h.cmap_inj (h.valid₁.embed_lt v₁ h1v b hb) (h.valid₁.embed_lt v₂ h2v a ha) hba ▸ hb

/-- `cjohnCarrierImg` surjects from `e₁.emb.carrier` onto `e₂.emb.carrier`. -/
theorem carrierImg_surj (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) {w : ℕ}
    (hw : w ∈ e₂.emb.carrier) : ∃ v ∈ e₁.emb.carrier, cjohnCarrierImg e₁ e₂ cmap v = w := by
  let S : Finset ℕ := (Finset.range e₁.emb.cells.length).filter fun i =>
    cmap.getD i 0 ∈ e₂.emb.cellIdx.getD w []
  have hcard : S.card = e₁.emb.subsetSize := by
    have hbi : S.card = (e₂.emb.cellIdx.getD w []).toFinset.card := Finset.card_bij
      (fun i _ => cmap.getD i 0)
      (fun i hi => List.mem_toFinset.mpr (mem_filter.mp hi).2)
      (fun a ha b hb heq => h.cmap_inj (Finset.mem_range.mp (mem_filter.mp ha).1)
        (Finset.mem_range.mp (mem_filter.mp hb).1) heq)
      (fun j hj => by
        obtain ⟨i, hi, hij⟩ := h.cmap_surj (h.valid₂.embed_lt w hw j (List.mem_toFinset.mp hj))
        exact ⟨i, mem_filter.mpr ⟨Finset.mem_range.mpr hi, hij ▸ List.mem_toFinset.mp hj⟩, hij⟩)
    rw [hbi, h.valid₂.embed_card w hw, h.subsetSize_eq]
  obtain ⟨v, hv, hveq⟩ := h.valid₁.embed_surj S (Finset.filter_subset _ _) hcard
  refine ⟨v, hv, h.valid₂.embed_inj _ (h.carrierImg_spec hv).1 w hw ?_⟩
  rw [(h.carrierImg_spec hv).2]
  ext j
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hveq ▸ List.mem_toFinset.mpr hi
    exact (mem_filter.mp hiS).2
  · intro hj
    obtain ⟨i, hi, hij⟩ := h.cmap_surj (h.valid₂.embed_lt w hw j hj)
    have hiS : i ∈ S := mem_filter.mpr ⟨Finset.mem_range.mpr hi, hij ▸ hj⟩
    exact ⟨i, List.mem_toFinset.mp (hveq.symm ▸ hiS), hij⟩

private theorem src_nodup_and_lt (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) :
    let src := ((List.range e₁.emb.cells.length).flatMap fun i => e₁.emb.cells.getD i []) ++
      e₁.emb.carrier ++ restSrc
    src.Nodup ∧ ∀ x ∈ src, x < m := by
  have hsc_nd : ((List.range e₁.emb.cells.length).flatMap fun i => e₁.emb.cells.getD i []).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i hi => (h.valid₁.cells_valid i (List.mem_range.mp hi)).2.1,
      List.nodup_range.imp_of_mem fun {i j} hi hj hne =>
        h.valid₁.cells_disj i (List.mem_range.mp hi) j (List.mem_range.mp hj) hne⟩
  refine ⟨(hsc_nd.append h.valid₁.carrier_nodup (List.disjoint_left.mpr fun u hu huc => by
      obtain ⟨i, hi, hui⟩ := List.mem_flatMap.mp hu
      exact h.valid₁.carrier_disj u huc i (List.mem_range.mp hi) hui)).append
      h.restSrc_nodup (List.disjoint_left.mpr fun u hu hur => by
        obtain ⟨hum, hrm⟩ := h.restSrc_sub u hur
        have hmr := (mem_cjohnRest_iff hum).mp hrm
        rcases List.mem_append.mp hu with hsc | hcar
        · obtain ⟨i, hi, hui⟩ := List.mem_flatMap.mp hsc
          have hi' := List.mem_range.mp hi
          exact hmr.2 (setOf m (e₁.emb.cells.getD i []))
            (mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hi' ▸ List.getElem_mem hi', rfl⟩)
            (mem_setOf.mpr hui)
        · exact hmr.1 (mem_setOf.mpr hcar)),
    fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h12 | h3
  · rcases List.mem_append.mp h12 with hsc | hcar
    · obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hsc
      exact (h.valid₁.cells_valid i (List.mem_range.mp hi)).2.2 x hxi
    · exact h.valid₁.carrier_lt x hcar
  · exact (h.restSrc_sub x h3).1

private theorem dst_nodup_and_lt (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) :
    let dst := ((List.range e₁.emb.cells.length).flatMap fun i =>
        e₂.emb.cells.getD (cmap.getD i 0) []) ++
      (e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap)) ++ restDst
    dst.Nodup ∧ ∀ x ∈ dst, x < m := by
  have hdc_nd : ((List.range e₁.emb.cells.length).flatMap fun i =>
      e₂.emb.cells.getD (cmap.getD i 0) []).Nodup :=
    List.nodup_flatMap.mpr
      ⟨fun i hi => (h.valid₂.cells_valid _ (h.cmap_getD_lt (List.mem_range.mp hi))).2.1,
       List.nodup_range.imp_of_mem fun {i j} hi hj hne =>
         h.valid₂.cells_disj _ (h.cmap_getD_lt (List.mem_range.mp hi)) _
           (h.cmap_getD_lt (List.mem_range.mp hj))
           (fun heq => hne (h.cmap_inj (List.mem_range.mp hi) (List.mem_range.mp hj) heq))⟩
  refine ⟨(hdc_nd.append (h.valid₁.carrier_nodup.map_on fun a ha b hb heq =>
      h.carrierImg_inj ha hb heq) (List.disjoint_left.mpr fun u hu huc => by
        obtain ⟨i, hi, hui⟩ := List.mem_flatMap.mp hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp huc
        exact h.valid₂.carrier_disj _ (h.carrierImg_spec hv).1 _
          (h.cmap_getD_lt (List.mem_range.mp hi)) hui)).append
      h.restDst_nodup (List.disjoint_left.mpr fun u hu hur => by
        obtain ⟨hum, hrm⟩ := h.restDst_sub u hur
        have hmr := (mem_cjohnRest_iff hum).mp hrm
        rcases List.mem_append.mp hu with hdc | hcar
        · obtain ⟨i, hi, hui⟩ := List.mem_flatMap.mp hdc
          have hci := h.cmap_getD_lt (List.mem_range.mp hi)
          exact hmr.2 (setOf m (e₂.emb.cells.getD (cmap.getD i 0) []))
            (mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hci ▸ List.getElem_mem hci, rfl⟩)
            (mem_setOf.mpr hui)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hcar
          exact hmr.1 (mem_setOf.mpr (h.carrierImg_spec hv).1)),
    fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h12 | h3
  · rcases List.mem_append.mp h12 with hdc | hcar
    · obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hdc
      exact (h.valid₂.cells_valid _ (h.cmap_getD_lt (List.mem_range.mp hi))).2.2 x hxi
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hcar
      exact h.valid₂.carrier_lt _ (h.carrierImg_spec hv).1
  · exact (h.restDst_sub x h3).1

private theorem mem_src_iff (_h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst)
    {x : ℕ} (hx : x < m) :
    x ∈ ((List.range e₁.emb.cells.length).flatMap fun i => e₁.emb.cells.getD i []) ++
        e₁.emb.carrier ++ restSrc ↔ x ∉ cjohnRest m e₁ ∨ x ∈ restSrc := by
  have hr := mem_cjohnRest_iff (e := e₁) hx
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((⟨i, hi, hxi⟩ | hcar) | hrest)
    · exact Or.inl fun h' => (hr.mp h').2 (setOf m (e₁.emb.cells.getD i []))
        (mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi, rfl⟩)
        (mem_setOf.mpr hxi)
    · exact Or.inl fun h' => (hr.mp h').1 (mem_setOf.mpr hcar)
    · exact Or.inr hrest
  · rintro (hnr | hrest)
    · by_cases hc : x ∈ e₁.emb.carrier
      · exact Or.inl (Or.inr hc)
      · have hex : ∃ A ∈ famOf m e₁.emb.cells, (⟨x, hx⟩ : Fin m) ∈ A := by
          by_contra h'
          push Not at h'
          exact hnr (hr.mpr ⟨fun h'' => hc (mem_setOf.mp h''), h'⟩)
        obtain ⟨A, hA, hxA⟩ := hex
        obtain ⟨c, hc', rfl⟩ := mem_famOf.mp hA
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
        exact Or.inl (Or.inl ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact mem_setOf.mp hxA⟩)
    · exact Or.inr hrest

private theorem mem_dst_iff (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst)
    {x : ℕ} (hx : x < m) :
    x ∈ ((List.range e₁.emb.cells.length).flatMap fun i =>
        e₂.emb.cells.getD (cmap.getD i 0) []) ++
        (e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap)) ++ restDst ↔
      x ∉ cjohnRest m e₂ ∨ x ∈ restDst := by
  have hr := mem_cjohnRest_iff (e := e₂) hx
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ((⟨i, hi, hxi⟩ | ⟨v, hv, rfl⟩) | hrest)
    · have hci := h.cmap_getD_lt hi
      exact Or.inl fun h' => (hr.mp h').2 (setOf m (e₂.emb.cells.getD (cmap.getD i 0) []))
        (mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hci ▸ List.getElem_mem hci, rfl⟩)
        (mem_setOf.mpr hxi)
    · exact Or.inl fun h' => (hr.mp h').1 (mem_setOf.mpr (h.carrierImg_spec hv).1)
    · exact Or.inr hrest
  · rintro (hnr | hrest)
    · by_cases hc : x ∈ e₂.emb.carrier
      · obtain ⟨v, hv, rfl⟩ := h.carrierImg_surj hc
        exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
      · have hex : ∃ A ∈ famOf m e₂.emb.cells, (⟨x, hx⟩ : Fin m) ∈ A := by
          by_contra h'
          push Not at h'
          exact hnr (hr.mpr ⟨fun h'' => hc (mem_setOf.mp h''), h'⟩)
        obtain ⟨A, hA, hxA⟩ := hex
        obtain ⟨c, hc', rfl⟩ := mem_famOf.mp hA
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        obtain ⟨i, hi, hij⟩ := h.cmap_surj hj
        exact Or.inl (Or.inl ⟨i, hi, by
          rw [hij, List.getD_eq_getElem _ _ hj]
          exact mem_setOf.mp hxA⟩)
    · exact Or.inr hrest

private theorem cell_flatMap_length_eq (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) :
    ((List.range e₁.emb.cells.length).flatMap fun i => e₁.emb.cells.getD i []).length =
      ((List.range e₁.emb.cells.length).flatMap fun i =>
        e₂.emb.cells.getD (cmap.getD i 0) []).length := by
  simp only [List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun i hi => h.cell_size_eq i (List.mem_range.mp hi))

end CJohnMatchHyp

/-- Validity of `cjohnMatchPerm` under `CJohnMatchHyp`. -/
theorem cjohnMatchPerm_valid {m : ℕ} {e₁ e₂ : ColoredJohnsonData} {cmap restSrc restDst : List ℕ}
    (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) :
    (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).Valid := by
  refine permFromLists_valid h.dst_nodup_and_lt.1
    (by simp only [List.length_append, List.length_map, h.cell_flatMap_length_eq, h.rest_length_eq])
    h.dst_nodup_and_lt.2 fun x hx => ?_
  rw [h.mem_src_iff hx, h.mem_dst_iff hx]
  constructor
  · rintro (h1 | h1)
    · by_contra h'
      push Not at h'
      exact h1 (h.rest_fixed₂ x hx h'.1 h'.2).1
    · by_contra h'
      push Not at h'
      exact (h.rest_fixed₂ x hx h'.1 h'.2).2 h1
  · rintro (h1 | h1)
    · by_contra h'
      push Not at h'
      exact h1 (h.rest_fixed₁ x hx h'.1 h'.2).1
    · by_contra h'
      push Not at h'
      exact (h.rest_fixed₁ x hx h'.1 h'.2).2.1 h1

/-- `cjohnMatchPerm` carries each cell `i` onto cell `cmap[i]`. -/
theorem cjohnMatchPerm_smul_cell {m : ℕ} {e₁ e₂ : ColoredJohnsonData}
    {cmap restSrc restDst : List ℕ} (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst)
    {i : ℕ} (hi : i < e₁.emb.cells.length) :
    (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
      (cjohnMatchPerm_valid h) • setOf m (e₁.emb.cells.getD i []) =
      setOf m (e₂.emb.cells.getD (cmap.getD i 0) []) := by
  have hci := h.cmap_getD_lt hi
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := mem_smul_finset.mp hy
    rw [Equiv.Perm.smul_def, mem_setOf, FinPerm.toPermAt_apply]
    let srcB := (List.range e₁.emb.cells.length).map fun j => e₁.emb.cells.getD j []
    let dstB := (List.range e₁.emb.cells.length).map fun j => e₂.emb.cells.getD (cmap.getD j 0) []
    have hnd : (srcB.flatten ++ (e₁.emb.carrier ++ restSrc)).Nodup := by
      rw [← List.append_assoc, ← List.flatMap_def]
      exact h.src_nodup_and_lt.1
    have hlen : (srcB.flatten ++ (e₁.emb.carrier ++ restSrc)).length =
        (dstB.flatten ++ (e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap) ++ restDst)).length := by
      rw [← List.append_assoc, ← List.append_assoc, ← List.flatMap_def, ← List.flatMap_def]
      simp only [List.length_append, List.length_map, h.cell_flatMap_length_eq, h.rest_length_eq]
    have hlt : ∀ x ∈ srcB.flatten ++ (e₁.emb.carrier ++ restSrc), x < m := by
      rw [← List.append_assoc, ← List.flatMap_def]
      exact h.src_nodup_and_lt.2
    have hm := permFromLists_flatten_mem (m := m) (srcB := srcB) (dstB := dstB)
      (sr := e₁.emb.carrier ++ restSrc)
      (dr := e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap) ++ restDst)
      (by simp only [srcB, dstB, List.length_map])
      (fun j hj => by
        have hj' : j < e₁.emb.cells.length := by
          simpa only [srcB, List.length_map, List.length_range] using hj
        simp only [srcB, dstB, List.getElem_map, List.getElem_range]
        exact h.cell_size_eq j hj')
      hnd hlen hlt (i := i) (by simp only [srcB, List.length_map, List.length_range, hi])
      (x := u.val) (by
        simp only [srcB, List.getElem_map, List.getElem_range]
        exact mem_setOf.mp hu)
    simp only [srcB, dstB, ← List.append_assoc, ← List.flatMap_def, List.getElem_map,
      List.getElem_range] at hm
    exact hm
  · rw [card_smul_finset,
      card_setOf_of_nodup (h.valid₁.cells_valid i hi).2.1 (h.valid₁.cells_valid i hi).2.2,
      card_setOf_of_nodup (h.valid₂.cells_valid _ hci).2.1 (h.valid₂.cells_valid _ hci).2.2,
      h.cell_size_eq i hi]

/-- `cjohnMatchPerm` acts on `e₁.emb.carrier` by `cjohnCarrierImg`. -/
theorem cjohnMatchPerm_apply_carrier {m : ℕ} {e₁ e₂ : ColoredJohnsonData}
    {cmap restSrc restDst : List ℕ} (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst)
    {v : Fin m} (hv : v.val ∈ e₁.emb.carrier) :
    ((cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
      (cjohnMatchPerm_valid h) v).val = cjohnCarrierImg e₁ e₂ cmap v.val := by
  set sc := (List.range e₁.emb.cells.length).flatMap fun i => e₁.emb.cells.getD i []
  set dc := (List.range e₁.emb.cells.length).flatMap fun i => e₂.emb.cells.getD (cmap.getD i 0) []
  obtain ⟨pos, hpos, hpv⟩ := List.getElem_of_mem hv
  have hcl : sc.length = dc.length := h.cell_flatMap_length_eq
  have hlen : (sc ++ e₁.emb.carrier ++ restSrc).length =
      (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap) ++ restDst).length := by
    simp [hcl, h.rest_length_eq]
  have hidx : sc.length + pos < (sc ++ e₁.emb.carrier ++ restSrc).length := by
    rw [List.length_append, List.length_append]
    omega
  have hs : (sc ++ e₁.emb.carrier ++ restSrc)[sc.length + pos]'hidx = v.val := by
    rw [List.getElem_append_left (by rw [List.length_append]; omega)]
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hpv]
  have hd : (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap) ++ restDst)[
      sc.length + pos]'(by omega) = cjohnCarrierImg e₁ e₂ cmap v.val := by
    rw [List.getElem_append_left (by rw [List.length_append, List.length_map]; omega)]
    have hge : dc.length ≤ sc.length + pos := by omega
    have hsub : sc.length + pos - dc.length = pos := by omega
    rw [List.getElem_append_right hge]
    simp only [hsub, List.getElem_map, hpv]
  rw [FinPerm.toPermAt_apply, cjohnMatchPerm, ← hd]
  conv_lhs => rw [← hs]
  exact permFromLists_apply_getElem h.src_nodup_and_lt.1 hlen h.src_nodup_and_lt.2 hidx

/-- `cjohnMatchPerm` fixes every rest point outside `restSrc`. -/
theorem cjohnMatchPerm_fix_rest {m : ℕ} {e₁ e₂ : ColoredJohnsonData}
    {cmap restSrc restDst : List ℕ} (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst)
    {u : Fin m} (hu : u.val ∈ cjohnRest m e₁) (hnr : u.val ∉ restSrc) :
    (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
      (cjohnMatchPerm_valid h) u = u := by
  refine Fin.ext ?_
  rw [FinPerm.toPermAt_apply, cjohnMatchPerm, permFromLists_applyNat u.isLt]
  have hnm : u.val ∉ ((List.range e₁.emb.cells.length).flatMap fun i => e₁.emb.cells.getD i []) ++
      e₁.emb.carrier ++ restSrc := by
    rw [h.mem_src_iff u.isLt]
    simp [hu, hnr]
  simp only [hnm, ↓reduceIte]

/-- `cjohnMatchPerm` sends `restSrc[i]` to `restDst[i]`. -/
theorem cjohnMatchPerm_apply_rest {m : ℕ} {e₁ e₂ : ColoredJohnsonData}
    {cmap restSrc restDst : List ℕ} (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst)
    {i : ℕ} (hi : i < restSrc.length) :
    ((cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
      (cjohnMatchPerm_valid h) ⟨restSrc[i], (h.restSrc_sub _ (List.getElem_mem hi)).1⟩).val =
      restDst[i]'(by have := h.rest_length_eq; omega) := by
  set sc := (List.range e₁.emb.cells.length).flatMap fun j => e₁.emb.cells.getD j []
  set dc := (List.range e₁.emb.cells.length).flatMap fun j => e₂.emb.cells.getD (cmap.getD j 0) []
  have hcl : sc.length = dc.length := h.cell_flatMap_length_eq
  have hlen : (sc ++ e₁.emb.carrier ++ restSrc).length =
      (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap) ++ restDst).length := by
    simp [hcl, h.rest_length_eq]
  have hidx : (sc ++ e₁.emb.carrier).length + i < (sc ++ e₁.emb.carrier ++ restSrc).length := by
    simp only [List.length_append]
    omega
  have hs : (sc ++ e₁.emb.carrier ++ restSrc)[(sc ++ e₁.emb.carrier).length + i]'hidx =
      restSrc[i] := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hd : (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap) ++ restDst)[
      (sc ++ e₁.emb.carrier).length + i]'(by rw [← hlen]; exact hidx) =
      restDst[i]'(by have := h.rest_length_eq; omega) := by
    have hl : (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap)).length =
        (sc ++ e₁.emb.carrier).length := by simp [hcl]
    have hge : (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap)).length ≤
        (sc ++ e₁.emb.carrier).length + i := by omega
    have hsub : (sc ++ e₁.emb.carrier).length + i -
        (dc ++ e₁.emb.carrier.map (cjohnCarrierImg e₁ e₂ cmap)).length = i := by omega
    rw [List.getElem_append_right hge]
    simp only [hsub]
  rw [FinPerm.toPermAt_apply, cjohnMatchPerm]
  dsimp only
  rw [← hs, ← hd]
  exact permFromLists_apply_getElem h.src_nodup_and_lt.1 hlen h.src_nodup_and_lt.2 hidx

/-- `cjohnMatchPerm` maps `e₁.emb.carrier` onto `e₂.emb.carrier` and `e₁.emb.cells` onto
`e₂.emb.cells`. -/
theorem cjohnMatchPerm_smul_carrier_and_cells {m : ℕ} {e₁ e₂ : ColoredJohnsonData}
    {cmap restSrc restDst : List ℕ} (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) :
    let π := (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
      (cjohnMatchPerm_valid h)
    π • setOf m e₁.emb.carrier = setOf m e₂.emb.carrier ∧
      π • famOf m e₁.emb.cells = famOf m e₂.emb.cells := by
  let π := (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
    (cjohnMatchPerm_valid h)
  change π • setOf m e₁.emb.carrier = setOf m e₂.emb.carrier ∧
    π • famOf m e₁.emb.cells = famOf m e₂.emb.cells
  refine ⟨Finset.ext fun y => ?_, Finset.ext fun B => ?_⟩
  · rw [mem_smul_finset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Equiv.Perm.smul_def, mem_setOf, cjohnMatchPerm_apply_carrier h (mem_setOf.mp hv)]
      exact (h.carrierImg_spec (mem_setOf.mp hv)).1
    · intro hy
      obtain ⟨v, hv, hfv⟩ := h.carrierImg_surj (mem_setOf.mp hy)
      refine ⟨⟨v, h.valid₁.carrier_lt v hv⟩, mem_setOf.mpr hv, Fin.ext ?_⟩
      exact (cjohnMatchPerm_apply_carrier h hv).trans hfv
  · rw [mem_smul_finset]
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨c, hc, rfl⟩ := mem_famOf.mp hA
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hci := h.cmap_getD_lt hi
      rw [← List.getD_eq_getElem _ _ hi, cjohnMatchPerm_smul_cell h hi]
      exact mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hci ▸ List.getElem_mem hci, rfl⟩
    · intro hB
      obtain ⟨c, hc, rfl⟩ := mem_famOf.mp hB
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨i, hi, hij⟩ := h.cmap_surj hj
      refine ⟨setOf m (e₁.emb.cells.getD i []),
        mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ hi ▸ List.getElem_mem hi, rfl⟩, ?_⟩
      rw [cjohnMatchPerm_smul_cell h hi, hij, List.getD_eq_getElem _ _ hj]

/-- A permutation mapping `carrier₁` to `carrier₂` and `cells₁` to `cells₂` preserves membership
in `carrier ∪ ⋃ cells`. -/
theorem smul_mem_carrier_or_cells_iff {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {J₁ J₂ : SoJJohnsonData}
    (hV : σ • setOf m J₁.carrier = setOf m J₂.carrier)
    (hΛ : σ • famOf m J₁.cells = famOf m J₂.cells) (x : Fin m) :
    (σ x ∈ setOf m J₂.carrier ∨ ∃ A ∈ famOf m J₂.cells, σ x ∈ A) ↔
      (x ∈ setOf m J₁.carrier ∨ ∃ A ∈ famOf m J₁.cells, x ∈ A) := by
  rw [← hV, ← hΛ]
  exact or_congr (smul_mem_smul_finset_iff σ) ⟨fun ⟨A, hA, hxA⟩ => by
    obtain ⟨B, hB, rfl⟩ := mem_smul_finset.mp hA
    exact ⟨B, hB, (smul_mem_smul_finset_iff σ).mp hxA⟩,
    fun ⟨B, hB, hxB⟩ => ⟨σ • B, smul_mem_smul_finset hB, smul_mem_smul_finset hxB⟩⟩

/-- **Main specification of `cjohnMatchPerm`:** under `CJohnMatchHyp`, `cjohnMatchPerm` transports
`e₁.toColoredCellJohnsonAt m` onto `e₂.toColoredCellJohnsonAt m`. -/
theorem cjohnMatchPerm_smul {m : ℕ} {e₁ e₂ : ColoredJohnsonData}
    {cmap restSrc restDst : List ℕ} (h : CJohnMatchHyp m e₁ e₂ cmap restSrc restDst) :
    (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
      (cjohnMatchPerm_valid h) • e₁.toColoredCellJohnsonAt m = e₂.toColoredCellJohnsonAt m := by
  let π := (cjohnMatchPerm m e₁ e₂ cmap restSrc restDst).toPermAt (cjohnMatchPerm_deg _ _ _ _ _ _)
    (cjohnMatchPerm_valid h)
  change π • e₁.toColoredCellJohnsonAt m = e₂.toColoredCellJohnsonAt m
  obtain ⟨hV, hΛ⟩ := cjohnMatchPerm_smul_carrier_and_cells h
  rw [smul_coloredCellJohnson_eq_iff]
  refine ⟨hV, hΛ, h.subsetSize_eq, fun v => ?_, fun x => ?_⟩
  · by_cases hv : v ∈ setOf m e₁.emb.carrier
    · ext B
      simp only [ColoredJohnsonData.toColoredCellJohnsonAt, SoJJohnsonData.toCellJohnsonAt_embed,
        mem_cellsOf, mem_smul_finset]
      rw [cjohnMatchPerm_apply_carrier h (mem_setOf.mp hv)]
      have hfe := (h.carrierImg_spec (mem_setOf.mp hv)).2
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨i, hi, rfl⟩ :=
          List.mem_map.mp (List.mem_toFinset.mp (hfe ▸ List.mem_toFinset.mpr hj))
        exact ⟨setOf m (e₁.emb.cells.getD i []), ⟨i, hi, rfl⟩,
          cjohnMatchPerm_smul_cell h (h.valid₁.embed_lt _ (mem_setOf.mp hv) i hi)⟩
      · rintro ⟨A, ⟨i, hi, rfl⟩, rfl⟩
        have hjm : cmap.getD i 0 ∈ e₂.emb.cellIdx.getD (cjohnCarrierImg e₁ e₂ cmap v.val) [] :=
          List.mem_toFinset.mp (hfe.symm ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
        exact ⟨cmap.getD i 0, hjm,
          (cjohnMatchPerm_smul_cell h (h.valid₁.embed_lt _ (mem_setOf.mp hv) i hi)).symm⟩
    · have hπv : π v ∉ setOf m e₂.emb.carrier := fun h' => hv <| by
        rw [← hV] at h'
        exact (smul_mem_smul_finset_iff π).mp h'
      simp only [ColoredJohnsonData.toColoredCellJohnsonAt, SoJJohnsonData.toCellJohnsonAt_embed]
      rw [h.valid₁.embed_trimmed v.val v.isLt (fun h' => hv (mem_setOf.mpr h')),
        h.valid₂.embed_trimmed (π v).val (π v).isLt (fun h' => hπv (mem_setOf.mpr h'))]
      simp [cellsOf]
  · simp only [ColoredJohnsonData.toColoredCellJohnsonAt]
    have hdom := smul_mem_carrier_or_cells_iff hV hΛ x
    split_ifs with h2d h1d h1d'
    · rfl
    · exact absurd (hdom.mp h2d) h1d
    · exact absurd (hdom.mpr h1d') h2d
    · have hxr : x.val ∈ cjohnRest m e₁ := (mem_cjohnRest_iff x.isLt).mpr <| by
        push Not at h1d'
        exact h1d'
      by_cases hxrs : x.val ∈ restSrc
      · obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxrs
        have hx' : x = ⟨restSrc[i], (h.restSrc_sub _ (List.getElem_mem hi)).1⟩ := Fin.ext hix.symm
        rw [hx', cjohnMatchPerm_apply_rest h hi, ← h.rest_color_eq i hi]
      · rw [cjohnMatchPerm_fix_rest h hxr hxrs, (h.rest_fixed₁ x.val x.isLt hxr hxrs).2.2]

/-! ### 3. Polynomial-time certificates for matching helpers -/

/-- `natListSetEq` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_natListSetEq {γ : Type} {encIn : γ ↪ List Bool}
    {xs ys : γ → List ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encUnary))
    (hys : ComputableInPolyTime ys encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => natListSetEq (xs x) (ys x)) encIn encBool := by
  polytime [natListSetEq]

/-- `cjohnRest` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cjohnRest {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {e : γ → ColoredJohnsonData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (he : ComputableInPolyTime e encIn encColoredJohnsonData) :
    ComputableInPolyTime (fun x => cjohnRest (m x) (e x)) encIn (encList encUnary) := by
  polytime [cjohnRest]

/-- `cjohnCarrierImg` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cjohnCarrierImg {γ : Type} {encIn : γ ↪ List Bool}
    {e₁ e₂ : γ → ColoredJohnsonData} {cmap : γ → List ℕ} {v : γ → ℕ}
    (h1 : ComputableInPolyTime e₁ encIn encColoredJohnsonData)
    (h2 : ComputableInPolyTime e₂ encIn encColoredJohnsonData)
    (hc : ComputableInPolyTime cmap encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => cjohnCarrierImg (e₁ x) (e₂ x) (cmap x) (v x))
      encIn encUnary := by
  polytime [cjohnCarrierImg]

/-- `cjohnMatchPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cjohnMatchPerm {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {e₁ e₂ : γ → ColoredJohnsonData} {cmap rs rd : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (h1 : ComputableInPolyTime e₁ encIn encColoredJohnsonData)
    (h2 : ComputableInPolyTime e₂ encIn encColoredJohnsonData)
    (hc : ComputableInPolyTime cmap encIn (encList encUnary))
    (hrs : ComputableInPolyTime rs encIn (encList encUnary))
    (hrd : ComputableInPolyTime rd encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => cjohnMatchPerm (m x) (e₁ x) (e₂ x) (cmap x) (rs x) (rd x))
      encIn encFinPerm := by
  polytime [cjohnMatchPerm]

/-- `cjohnFirstCell` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cjohnFirstCell {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → ColoredJohnsonData} {i : γ → ℕ}
    (he : ComputableInPolyTime e encIn encColoredJohnsonData)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => cjohnFirstCell (e x) (i x)) encIn encUnary := by
  polytime [cjohnFirstCell]

/-- `cjohnCellSwapMap` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_cjohnCellSwapMap {γ : Type} {encIn : γ ↪ List Bool}
    {k i₀ i : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (h0 : ComputableInPolyTime i₀ encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => cjohnCellSwapMap (k x) (i₀ x) (i x))
      encIn (encList encUnary) := by
  polytime [cjohnCellSwapMap]

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
