/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.StepPolyTime

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.GetD

/-!
# Semantic Soundness of the Bipartite Split-or-Johnson Step Engine

Proves semantic faithfulness, liveness, invariant preservation, Johnson cell-carrier disjointness,
and strict cell-count decrease for the bipartite (`kind = 1`) Split-or-Johnson step engine
(`StepPolyTime.contBStep`, `StepPolyTime.dlContStep`, and `StepPolyTime.bipartiteSojStep`; tracking
issue `https://github.com/cslib-community/cslib-frontier/issues/23324`).

Every branch of `Bipartite.bstep` is covered directly against the foundational `ChoiceTree`,
`Bipartite`, `DesignLemma`, and `CoherentConfig` theories:

* **No large twin-free degree**: emits the wrapped twin-partition leaf via `twinPartData`.
* **Exact binomial count**: emits the trimmed Johnson-scheme leaf via `johnsonData`, with
  `∀ a ∈ J.cells, Disjoint a J.carrier`.
* **Base case (`IsBase`)**: hands off to a `kind = 2` incremental enumeration frame.
* **Ray-Chaudhuri-Wilson `bigTwins` shrink**: `bigTwinsList` has length strictly less than
  `fr.cells.length`, so `pickSideData` strictly shrinks the cell count while preserving
  `BipFrameInv`.
* **Capped `d`-ary WL + Design Lemma + `2`-WL + coherent SoJ**: `goodListCapped` is nonempty by
  `design_lemma`, and every good tuple triggers `dlContStep_spec` -> `contBStep_spec` ->
  `cohSojStep_spec` or `pickSideThird_spec`.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.contBStep_spec`: soundness of `contBStep` on a
  `2`-WL-stabilized code coloring.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.dlContStep_spec`: soundness of `dlContStep` at any
  Design Lemma good list.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.bipartiteSojStep_spec`: complete five-branch
  semantic soundness and strict cell-count decrease for `bipartiteSojStep`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [BipartiteValid.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteValid.lean)
  and
  [StepProg.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SoJTree/StepProg.lean).
  Modified per Apache-2.0 Section 4(b): proved direct semantic faithfulness and soundness of the
  concrete `ComputableInPolyTime` bipartite step engine (`StepPolyTime.bipartiteSojStep`) against
  the foundational `ChoiceTree`, `Bipartite`, and `DesignLemma` theories, including Johnson
  cell-carrier disjointness and strict cell-count decrease.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

/-! ### 1. Equivariance helpers for coherent colorings and twin classes -/

private theorem isCoherent2_comp_equiv {V U α : Type*} [Finite V] [Finite U] (e : V ≃ U)
    {c : U → U → α} (hc : IsCoherent2 c) :
    IsCoherent2 fun x y : V => c (e x) (e y) where
  diag_iff h := by simpa [e.injective.eq_iff] using hc.diag_iff h
  transpose_eq h := hc.transpose_eq h
  left_diag_eq h := hc.left_diag_eq h
  right_diag_eq h := hc.right_diag_eq h
  inter_card_eq {x y x' y'} h r s := by
    have he1 : Nat.card {z : V // c (e x) (e z) = r ∧ c (e z) (e y) = s} =
        Nat.card {z : U // c (e x) z = r ∧ c z (e y) = s} :=
      Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
    have he2 : Nat.card {z : V // c (e x') (e z) = r ∧ c (e z) (e y') = s} =
        Nat.card {z : U // c (e x') z = r ∧ c z (e y') = s} :=
      Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
    rw [he1, he2]
    exact hc.inter_card_eq h r s

private theorem isCoh2On_range_of_isCoherent2 {C : PairColoring} {n : ℕ}
    (hn : C.numVerts = n) (hc : IsCoherent2 C.toFun) :
    IsCoh2On (Finset.range n) C.getColor := by
  let e : {u : ℕ // u ∈ Finset.range n} ≃ Fin C.numVerts :=
    { toFun := fun u => ⟨u.val, hn.symm ▸ mem_range.mp u.property⟩
      invFun := fun i => ⟨i.val, mem_range.mpr (hn ▸ i.isLt)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  rw [isCoh2On_iff]
  exact isCoherent2_comp_equiv e hc

private theorem isTwin_comp_equiv {V U : Type*} [DecidableEq V] [DecidableEq U] {d : ℕ}
    (e : V ≃ U) {f : (Fin d → U) → ℕ} {u w : V} :
    IsTwin (fun x => f (e ∘ x)) u w ↔ IsTwin f (e u) (e w) := by
  have hswap (x : Fin d → V) :
      e ∘ ⇑(Equiv.swap u w) ∘ x = ⇑(Equiv.swap (e u) (e w)) ∘ (e ∘ x) := by
    funext i
    simp only [Function.comp_apply]
    by_cases h1 : x i = u
    · simp [h1]
    · by_cases h2 : x i = w
      · simp [h2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (e.injective.ne h1) (e.injective.ne h2)]
  rw [isTwin_iff, isTwin_iff]
  refine ⟨fun h y => ?_, fun h x => ?_⟩
  · have := h (e.symm ∘ y)
    rw [hswap] at this
    have hy : e ∘ e.symm ∘ y = y := funext fun i => e.apply_symm_apply (y i)
    rwa [hy] at this
  · rw [hswap]
    exact h (e ∘ x)

/-! ### 2. Bipartite frame restriction and side selection -/

private theorem restrictBipFrame_bInv {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts js : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (hjs_nd : js.Nodup) (hjs_lt : ∀ j ∈ js, j < fr.cells.length)
    (htw : ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
        (setOf fr.deg pts).card + 2) :
    BipFrameInv t (restrictBipFrame fr pts js)
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces } := by
  obtain ⟨_, hth, hcap, hpteq, hfameq, hcnd', hrel'⟩ :=
    restrictBipFrame_spec hinv.cells_nodup hjs_nd hjs_lt
  have hsub_fam : cellsOf fr.deg fr.cells js ⊆ famOf fr.deg fr.cells := fun s hs => by
    obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
    exact mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ (hjs_lt j hj) ▸
      List.getElem_mem (hjs_lt j hj), rfl⟩
  have hw' := hinv.wrap_valid.cons_piece hpts_sub
    (by rw [card_sdiff_of_subset hpts_sub, card_setOf_of_nodup hpts_nd hpts_lt]
        have := hinv.bInv.v₁_le
        omega)
    (D := fr.points.filter fun u => !(decide (u ∈ pts))) (by ext x; simp [mem_setOf])
  refine ⟨hth.trans hinv.threshold_eq, hcap ▸ hinv.cap_ge, hpts_nd, hpts_lt, hcnd',
    fun s hs => (hinv.cells_disj_points s (hsub_fam (hfameq ▸ hs))).mono_right (hpteq ▸ hpts_sub),
    ⟨fun s hs => hinv.bInv.cells_ne s (hsub_fam (hfameq ▸ hs)),
      fun s hs s' hs' hne => hinv.bInv.cells_disj s (hsub_fam (hfameq ▸ hs))
        s' (hsub_fam (hfameq ▸ hs')) hne,
      (card_le_card (hfameq ▸ hsub_fam)).trans hinv.bInv.v_le,
      (card_le_card (hpteq ▸ hpts_sub)).trans hinv.bInv.v₁_le, fun (x : Fin fr.deg) hx => ?_⟩, hw'⟩
  let A' : Fin fr.deg → Finset (Fin fr.deg) → Bool := (restrictBipFrame fr pts js).toRel
  have hbtc : bipTwinClass (setOf fr.deg pts)
      (famOf fr.deg (restrictBipFrame fr pts js).cells) A' x =
      bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x := by
    rw [hfameq]
    ext y
    simp only [mem_bipTwinClass]
    exact and_congr_right fun _ => forall₂_congr fun s hs => by
      change (restrictBipFrame fr pts js).toRel x s = (restrictBipFrame fr pts js).toRel y s ↔ _
      rw [hrel' x hs, hrel' y hs]
  have h1 := htw x (hpteq ▸ hx)
  have h2 := (card_le_card hpts_sub).trans hinv.bInv.v₁_le
  have hpt : (restrictBipFrame fr pts js).points = pts := rfl
  change (bipTwinClass (setOf fr.deg (restrictBipFrame fr pts js).points)
    (famOf fr.deg (restrictBipFrame fr pts js).cells) A' x).card ≤ t
  rw [hpt, hbtc]
  omega

private theorem pickSideData_nodup_lt (fr : BipSoJFrame) (pts : List ℕ) {js : List ℕ}
    (hnd : js.Nodup) (hlt : ∀ j ∈ js, j < fr.cells.length) :
    (pickSideData fr pts js).Nodup ∧
      (∀ j ∈ pickSideData fr pts js, j < fr.cells.length) ∧
      ((pickSideData fr pts js).length = js.length ∨
        (pickSideData fr pts js).length = fr.cells.length - js.length) := by
  dsimp only [pickSideData]
  split_ifs
  · exact ⟨hnd, hlt, Or.inl rfl⟩
  · refine ⟨List.nodup_range.filter _, fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1,
      Or.inr ?_⟩
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hsub : js.toFinset ⊆ Finset.range fr.cells.length := fun j hj =>
      mem_range.mpr (hlt j (List.mem_toFinset.mp hj))
    have heq : ((List.range fr.cells.length).filter fun j => !(decide (j ∈ js))).toFinset =
        Finset.range fr.cells.length \ js.toFinset := by
      ext j
      simp
    rw [heq, card_sdiff_of_subset hsub, Finset.card_range, List.toFinset_card_of_nodup hnd]

private theorem pickSideData_twin_bound {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {pts js : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hjs_lt : ∀ j ∈ js, j < fr.cells.length) :
    ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells (pickSideData fr pts js))
        fr.toRel x).card < (setOf fr.deg pts).card + 2 := by
  rw [cellsOf_pickSideData hcnd hpts_nd hpts_lt hjs_lt, pickSide_eq]
  have hsub : cellsOf fr.deg fr.cells js ⊆ famOf fr.deg fr.cells := fun s hs => by
    obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
    exact mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ (hjs_lt j hj) ▸
      List.getElem_mem (hjs_lt j hj), rfl⟩
  split_ifs with h
  · exact h
  · exact (bipTwinClass_split (by rwa [union_sdiff_of_subset hsub])).resolve_left h

private theorem pickSideThird_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts col : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length)
    (hsmall : ∀ j < fr.cells.length,
      ((List.range fr.cells.length).filter fun k =>
        decide (col.getD k 0 = col.getD j 0)).length ≤ 2 * fr.cells.length / 3) :
    let js := pickSideData fr pts (selThirdData (List.range fr.cells.length) col)
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide (3 * js.length ≤ 2 * fr.cells.length) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  obtain ⟨hs_nd, hs_mem⟩ :=
    selThirdData_nodup_subset (col := col) (List.nodup_range (n := fr.cells.length))
  have hs_lt : ∀ j ∈ selThirdData (List.range fr.cells.length) col, j < fr.cells.length :=
    fun j hj => List.mem_range.mp (hs_mem j hj)
  have hall_k (k : ℕ) :
      ((List.range fr.cells.length).filter fun x => decide (col.getD x 0 = k)).length ≤
        2 * (List.range fr.cells.length).length / 3 := by
    by_cases he : ∃ j < fr.cells.length, col.getD j 0 = k
    · obtain ⟨j, hj, rfl⟩ := he
      simpa only [List.length_range] using hsmall j hj
    · have hnil : ((List.range fr.cells.length).filter fun x => decide (col.getD x 0 = k)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          simp only [decide_eq_true_eq]
          exact fun h => he ⟨x, List.mem_range.mp hx, h⟩
      rw [hnil]
      simp
  obtain ⟨h1, h2⟩ := selThirdData_card_spec (by simp; omega) hall_k
  rw [List.length_range] at h1 h2
  obtain ⟨hjs_nd, hjs_lt, hjs_len⟩ := pickSideData_nodup_lt fr pts hs_nd hs_lt
  have h3 : 3 * (pickSideData fr pts (selThirdData (List.range fr.cells.length) col)).length ≤
      2 * fr.cells.length := by
    rcases hjs_len with e | e <;> omega
  dsimp only
  rw [ite_eq_left (decide_eq_true h3)]
  refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun ch hch => ?_⟩
  obtain rfl := List.mem_singleton.mp hch
  refine ⟨rfl, rfl, restrictBipFrame_bInv hinv hpts_nd hpts_lt hpts_sub hpts_card hjs_nd hjs_lt
    (pickSideData_twin_bound hinv.cells_nodup hpts_nd hpts_lt htf hs_lt),
    by simpa only [restrictBipFrame, List.length_map] using h3,
    by simpa only [restrictBipFrame, List.length_map] using
      (show (pickSideData fr pts _).length < fr.cells.length by omega)⟩

private theorem dominant_range_filter_eq {n k : ℕ} {f : ℕ → ℕ}
    (hk : n < 2 * k + 2) {j₀ : ℕ}
    (hbig : k < ((List.range n).filter fun z => decide (f z = f j₀)).length) :
    ((List.range n).filter fun y =>
      decide (k < ((List.range n).filter fun z => decide (f z = f y)).length)) =
      (List.range n).filter fun y => decide (f y = f j₀) := by
  refine List.filter_congr fun y _ => Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  refine ⟨fun h => by_contra fun hne => ?_, fun h => by simpa only [h] using hbig⟩
  have hcard (a : ℕ) : ((List.range n).filter fun z => decide (f z = a)).length =
      ((Finset.range n).filter fun z => f z = a).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext z
    simp
  have h1 := hcard (f y)
  have h2 := hcard (f j₀)
  have hdj : Disjoint ((Finset.range n).filter fun z => f z = f y)
      ((Finset.range n).filter fun z => f z = f j₀) :=
    disjoint_filter.mpr fun _ _ a b => hne (a.symm.trans b)
  have hsub : ((Finset.range n).filter fun z => f z = f y) ∪
      ((Finset.range n).filter fun z => f z = f j₀) ⊆ Finset.range n :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hcr := Finset.card_range n
  finset_card

/-! ### 3. `2`-WL code coloring refinement and `contBStep` / `dlContStep` soundness -/

private theorem wl2Code_refines_quadrants {fr : BipSoJFrame} {pts : List ℕ} {Y : PairColoring} :
    let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
    let np := pts.length
    let nc := fr.cells.length
    (∀ i < np, ∀ j < nc, cQ.getColor i i ≠ cQ.getColor (np + j) (np + j)) ∧
    (∀ i < np, ∀ j < nc, ∀ i' < np, ∀ j' < nc,
      cQ.getColor i (np + j) = cQ.getColor i' (np + j') →
        fr.edge (pts.getD i 0) j = fr.edge (pts.getD i' 0) j') ∧
    (∀ j₁ < nc, ∀ j₂ < nc, ∀ k₁ < nc, ∀ k₂ < nc,
      cQ.getColor (np + j₁) (np + j₂) = cQ.getColor (np + k₁) (np + k₂) →
        Y.getColor j₁ j₂ = Y.getColor k₁ k₂) := by
  intro cQ np nc
  have hcell (a b : ℕ) (ha : a < np + nc) (hb : b < np + nc) :
      (buildCodeColoring fr pts Y).getColor a b =
        if decide (a < np) then
          if decide (b < np) then 0
          else if fr.edge (pts.getD a 0) (b - np) then 1 else 2
        else if decide (b < np) then
          if fr.edge (pts.getD b 0) (a - np) then 3 else 4
        else 5 + Y.getColor (a - np) (b - np) := by
    change ((List.range (np + nc)).flatMap fun i => (List.range (np + nc)).map _).getD
      (a * (np + nc) + b) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_flatMap_mul_add (List.range (np + nc)) _ (np + nc)
      (fun _ _ => by simp) (by simpa using ha) hb, List.getElem_range, List.getElem?_map,
      List.getElem?_eq_getElem (by simpa using hb), List.getElem_range]
    rfl
  have href {a b a' b' : ℕ} (ha : a < np + nc) (hb : b < np + nc)
      (ha' : a' < np + nc) (hb' : b' < np + nc)
      (he : cQ.getColor a b = cQ.getColor a' b') :
      (buildCodeColoring fr pts Y).getColor a b = (buildCodeColoring fr pts Y).getColor a' b' :=
    wl2Stabilize_refines (buildCodeColoring fr pts Y)
      (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) (u' := ⟨a', ha'⟩) (v' := ⟨b', hb'⟩) he
  refine ⟨fun i hi j hj he => ?_, fun i hi j hj i' hi' j' hj' he => ?_,
    fun j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ he => ?_⟩
  · have h := href (by omega) (by omega) (by omega) (by omega) he
    rw [hcell i i (by omega) (by omega), hcell (np + j) (np + j) (by omega) (by omega)] at h
    simp [hi] at h
    omega
  · have h := href (by omega) (by omega) (by omega) (by omega) he
    rw [hcell i (np + j) (by omega) (by omega), hcell i' (np + j') (by omega) (by omega)] at h
    simp only [hi, hi', decide_true, ↓reduceIte, show ¬ np + j < np by omega,
      show ¬ np + j' < np by omega, decide_false, Bool.false_eq_true, Nat.add_sub_cancel_left] at h
    cases h1 : fr.edge (pts.getD i 0) j <;> cases h2 : fr.edge (pts.getD i' 0) j' <;> simp_all
  · have h := href (by omega) (by omega) (by omega) (by omega) he
    rw [hcell (np + j₁) (np + j₂) (by omega) (by omega),
      hcell (np + k₁) (np + k₂) (by omega) (by omega)] at h
    simp only [show ¬ np + j₁ < np by omega, show ¬ np + j₂ < np by omega,
      show ¬ np + k₁ < np by omega, show ¬ np + k₂ < np by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left] at h
    omega

private theorem contBStep_not_isClique {fr : BipSoJFrame} {pts : List ℕ} {Y : PairColoring}
    (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C)
    {C₂ : List ℕ} (hC₂_nd : C₂.Nodup) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hC₂_big : 2 * fr.cells.length / 3 < C₂.length)
    (hC₂_hom : ∀ j ∈ C₂, ∀ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j) (pts.length + j) =
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j') (pts.length + j')) :
    ¬ IsClique (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
        (C₂.map (pts.length + ·)).toFinset := by
  have hYref := (wl2Code_refines_quadrants (fr := fr) (pts := pts) (Y := Y)).2.2
  let C₂F : Finset (Fin fr.cells.length) := setOf fr.cells.length C₂
  have hC₂F_card : C₂F.card = C₂.length := card_setOf_of_nodup hC₂_nd hC₂_lt
  obtain ⟨w₁, hw₁⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ C₂F) (subset_univ C)
    (by rw [card_univ, Fintype.card_fin, hC₂F_card]; omega)
  obtain ⟨hw₁₂, hw₁C⟩ := mem_inter.mp hw₁
  intro hcl
  have hle : C₂F.card ≤ (C.filter fun w => w ∈ C₂F).card := card_le_card fun w hw => by
    refine mem_filter.mpr ⟨(hCcls w₁ hw₁C w).mpr ?_, hw⟩
    exact hYref w.val w.isLt w.val w.isLt w₁.val w₁.isLt w₁.val w₁.isLt
      (hC₂_hom w.val (mem_setOf.mp hw) w₁.val (mem_setOf.mp hw₁₂))
  have hY'_coh : IsCoherent2 (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) :=
    isCoherent2_comp_equiv (Fin.castOrderIso hY_n.symm).toEquiv hY_coh
  have hC_le : C.card ≤ fr.cells.length := (card_le_univ C).trans_eq (Fintype.card_fin _)
  refine (hY'_coh.isCoh2On_univ.subset (subset_univ C) fun w hw w' _ e =>
      (hCcls w hw w').mpr e.symm).not_isClique_of_large
    (isHomog_iff.mpr fun w hw w' hw' => ((hCcls w hw w').mp hw').symm)
    hnc (filter_subset (fun w => w ∈ C₂F) C) (by omega) <|
    isClique_iff.mpr fun a ha b hb a' ha' b' hb' hab ha'b' => ?_
  have hmem {w : Fin fr.cells.length} (hw : w ∈ C.filter fun w => w ∈ C₂F) :
      pts.length + w.val ∈ (C₂.map (pts.length + ·)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (mem_setOf.mp (mem_filter.mp hw).2))
  exact hYref a.val a.isLt b.val b.isLt a'.val a'.isLt b'.val b'.isLt
    (isClique_iff.mp hcl _ (hmem ha) _ (hmem hb) _ (hmem ha') _ (hmem hb')
      (fun h => hab (Fin.ext (by omega))) (fun h => ha'b' (Fin.ext (by omega))))

private theorem contBStep_cohHyp {fr : BipSoJFrame} {pts : List ℕ} {Y : PairColoring}
    {C₁Idx C₂ : List ℕ}
    (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    {i₀ : ℕ} (hmemC₁ : ∀ i < pts.length, i ∈ C₁Idx ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i i =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i₀ i₀)
    {j₀ : ℕ} (hmemC₂ : ∀ j < fr.cells.length, j ∈ C₂ ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j) (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j₀) (pts.length + j₀))
    (hnc : ∃ i ∈ C₁Idx, ∃ j ∈ C₂, ∃ i' ∈ C₁Idx, ∃ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) ≠
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j'))
    (hncl : ¬ IsClique (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
      (C₂.map (pts.length + ·)).toFinset) :
    CohHyp C₁Idx.toFinset (C₂.map (pts.length + ·)).toFinset
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor := by
  have hsep := (wl2Code_refines_quadrants (fr := fr) (pts := pts) (Y := Y)).1
  have hcohU : IsCoh2On (Finset.range (pts.length + fr.cells.length))
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor :=
    isCoh2On_range_of_isCoherent2 (wl2Stabilize_numVerts _) (isCoherent2_wl2Stabilize _)
  have hsub : C₁Idx.toFinset ∪ (C₂.map (pts.length + ·)).toFinset ⊆
      Finset.range (pts.length + fr.cells.length) := fun u hu => by
    rcases mem_union.mp hu with h1 | h2
    · exact mem_range.mpr (by have := hC₁_lt u (List.mem_toFinset.mp h1); omega)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
      exact mem_range.mpr (by have := hC₂_lt j hj; omega)
  obtain ⟨i₁, hi₁, j₁, hj₁, i₂, hi₂, j₂, hj₂, hne⟩ := hnc
  refine ⟨hcohU.subset hsub fun u hu v hv he => ?_,
    isHomog_iff.mpr fun a ha b hb =>
      ((hmemC₁ a (hC₁_lt a (List.mem_toFinset.mp ha))).mp (List.mem_toFinset.mp ha)).trans
        ((hmemC₁ b (hC₁_lt b (List.mem_toFinset.mp hb))).mp (List.mem_toFinset.mp hb)).symm,
    isHomog_iff.mpr fun a ha b hb => by
      obtain ⟨ja, hja, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨jb, hjb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact ((hmemC₂ ja (hC₂_lt ja hja)).mp hja).trans ((hmemC₂ jb (hC₂_lt jb hjb)).mp hjb).symm,
    fun a ha b hb => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact hsep a (hC₁_lt a (List.mem_toFinset.mp ha)) j (hC₂_lt j hj),
    ⟨i₁, List.mem_toFinset.mpr hi₁, pts.length + j₁,
      List.mem_toFinset.mpr (List.mem_map_of_mem hj₁),
      i₂, List.mem_toFinset.mpr hi₂, pts.length + j₂,
      List.mem_toFinset.mpr (List.mem_map_of_mem hj₂), hne⟩, hncl⟩
  have hvlt := mem_range.mp hv
  rcases mem_union.mp hu with h1 | h2
  · have hu' := List.mem_toFinset.mp h1
    by_cases hvp : v < pts.length
    · exact mem_union_left _ (List.mem_toFinset.mpr ((hmemC₁ v hvp).mpr
        (he.symm.trans ((hmemC₁ u (hC₁_lt u hu')).mp hu'))))
    · exact absurd (by simpa [show pts.length + (v - pts.length) = v by omega] using he)
        (hsep u (hC₁_lt u hu') (v - pts.length) (by omega))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    by_cases hvp : v < pts.length
    · exact absurd he.symm (hsep v hvp j (hC₂_lt j hj))
    · refine mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨v - pts.length, (hmemC₂ (v - pts.length) (by omega)).mpr ?_, by omega⟩))
      rw [show pts.length + (v - pts.length) = v by omega]
      exact he.symm.trans ((hmemC₂ j (hC₂_lt j hj)).mp hj)

private theorem cellsOf_compl_eq_sdiff {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {C₂ : List ℕ}
    (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length) :
    cellsOf fr.deg fr.cells ((List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))) =
      famOf fr.deg fr.cells \ cellsOf fr.deg fr.cells C₂ := by
  ext s
  simp only [mem_cellsOf, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_sdiff, mem_famOf]
  refine ⟨fun ⟨j, ⟨hj, hnj⟩, hs⟩ =>
      ⟨⟨_, List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj, hs⟩, fun ⟨k, hk, heq⟩ => hnj ?_⟩,
    fun ⟨⟨c, hc, hs⟩, hns⟩ => ?_⟩
  · have hklt := hC₂_lt k hk
    have hkj : setOf fr.deg (fr.cells.getD k []) = setOf fr.deg (fr.cells.getD j []) :=
      heq.trans hs.symm
    rw [List.getD_eq_getElem _ _ hklt, List.getD_eq_getElem _ _ hj] at hkj
    have hidx : k = j := (List.Nodup.getElem_inj_iff hcnd).mp (show
      (fr.cells.map (setOf fr.deg))[k]'(by simpa using hklt) =
      (fr.cells.map (setOf fr.deg))[j]'(by simpa using hj) by simpa using hkj)
    exact hidx ▸ hk
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, ⟨hj, fun hm => hns ⟨j, hm, by rw [List.getD_eq_getElem _ _ hj, hs]⟩⟩,
      by rw [List.getD_eq_getElem _ _ hj, hs]⟩

private theorem contBStep_const_twin_bound {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    {Y : PairColoring} {C₁Idx C₂ : List ℕ}
    (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length) (hC₁_big : t < C₁Idx.length)
    (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hconst : ∀ i ∈ C₁Idx, ∀ j ∈ C₂, ∀ i' ∈ C₁Idx, ∀ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j')) :
    let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
    ∀ x ∈ setOf fr.deg pts,
      2 * (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells js) fr.toRel x).card <
        (setOf fr.deg pts).card + 2 := by
  intro js
  have hsubC₂ : cellsOf fr.deg fr.cells C₂ ⊆ famOf fr.deg fr.cells := fun s hs => by
    obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
    exact mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ (hC₂_lt j hj) ▸
      List.getElem_mem (hC₂_lt j hj), rfl⟩
  have hjs_sdiff := cellsOf_compl_eq_sdiff hinv.cells_nodup hC₂_lt
  rcases bipTwinClass_split (V₁ := setOf fr.deg pts) (C := cellsOf fr.deg fr.cells C₂)
      (C' := cellsOf fr.deg fr.cells js) (A := fr.toRel)
      (by rw [hjs_sdiff, union_sdiff_of_subset hsubC₂]; exact htf) with h1 | h2
  · exfalso
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil C₁Idx (by intro h; simp [h] at hC₁_big)
    let x₀ : Fin fr.deg := ⟨pts.getD i₀ 0,
      hpts_lt _ (List.getD_eq_getElem _ _ (hC₁_lt i₀ hi₀) ▸ List.getElem_mem (hC₁_lt i₀ hi₀))⟩
    have hAref := (wl2Code_refines_quadrants (fr := fr) (pts := pts) (Y := Y)).2.1
    have hle : C₁Idx.length ≤
        (bipTwinClass (setOf fr.deg pts) (cellsOf fr.deg fr.cells C₂) fr.toRel x₀).card := by
      rw [← List.toFinset_card_of_nodup hC₁_nd]
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ C₁Idx then
          ⟨pts.getD i 0,
            hpts_lt _ (List.getD_eq_getElem _ _ (hC₁_lt i hi) ▸ List.getElem_mem (hC₁_lt i hi))⟩
        else x₀) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      · have hi' := List.mem_toFinset.mp hi
        simp only [hi', ↓reduceDIte]
        refine mem_bipTwinClass.mpr ⟨mem_setOf.mpr (by
            dsimp only
            rw [List.getD_eq_getElem _ _ (hC₁_lt i hi')]
            exact List.getElem_mem _), fun s hs => ?_⟩
        obtain ⟨j, hj, rfl⟩ := mem_cellsOf.mp hs
        rw [fr.toRel_cell hinv.cells_nodup _ (hC₂_lt j hj),
          fr.toRel_cell hinv.cells_nodup _ (hC₂_lt j hj)]
        exact (hAref i (hC₁_lt i hi') j (hC₂_lt j hj) i₀ (hC₁_lt i₀ hi₀) j (hC₂_lt j hj)
          (hconst i hi' j hj i₀ hi₀ j hj)).symm
      · have h1' := List.mem_toFinset.mp hi₁
        have h2' := List.mem_toFinset.mp hi₂
        simp only [h1', h2', ↓reduceDIte] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [List.getD_eq_getElem _ _ (hC₁_lt i₁ h1'), List.getD_eq_getElem _ _ (hC₁_lt i₂ h2')]
          at hval
        exact (List.Nodup.getElem_inj_iff hpts_nd).mp hval
    have hx₀ : x₀ ∈ setOf fr.deg pts := mem_setOf.mpr (by
      change pts.getD i₀ 0 ∈ pts
      rw [List.getD_eq_getElem _ _ (hC₁_lt i₀ hi₀)]
      exact List.getElem_mem _)
    have hpts_le : (setOf fr.deg pts).card ≤ 2 * t :=
      (card_le_card hpts_sub).trans hinv.bInv.v₁_le
    have := h1 x₀ hx₀
    omega
  · exact h2

private theorem contBStep_const_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length) {Y : PairColoring}
    {C₁Idx C₂ : List ℕ} (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length)
    (hC₁_big : t < C₁Idx.length) (hC₂_nd : C₂.Nodup) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hC₂_big : 2 * fr.cells.length / 3 < C₂.length)
    (hconst : ∀ i ∈ C₁Idx, ∀ j ∈ C₂, ∀ i' ∈ C₁Idx, ∀ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j')) :
    let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide (3 * js.length ≤ 2 * fr.cells.length) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
  have hjs_nd : js.Nodup := List.nodup_range.filter _
  have hjs_lt : ∀ j ∈ js, j < fr.cells.length := fun j hj =>
    List.mem_range.mp (List.mem_filter.mp hj).1
  have hjs_len : js.length = fr.cells.length - C₂.length := by
    rw [← List.toFinset_card_of_nodup hjs_nd]
    have hsub : C₂.toFinset ⊆ Finset.range fr.cells.length := fun j hj =>
      mem_range.mpr (hC₂_lt j (List.mem_toFinset.mp hj))
    have heq : js.toFinset = Finset.range fr.cells.length \ C₂.toFinset := by
      ext j
      simp [js]
    rw [heq, card_sdiff_of_subset hsub, Finset.card_range, List.toFinset_card_of_nodup hC₂_nd]
  have h3 : 3 * js.length ≤ 2 * fr.cells.length := by omega
  have htw := contBStep_const_twin_bound hinv hpts_nd hpts_lt hpts_sub htf hC₁_nd hC₁_lt hC₁_big
    hC₂_lt hconst
  dsimp only
  rw [ite_eq_left (decide_eq_true h3)]
  refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun ch hch => ?_⟩
  obtain rfl := List.mem_singleton.mp hch
  exact ⟨rfl, rfl, restrictBipFrame_bInv hinv hpts_nd hpts_lt hpts_sub hpts_card hjs_nd hjs_lt htw,
    by simpa only [restrictBipFrame, List.length_map] using h3,
    by simpa only [restrictBipFrame, List.length_map] using
      (show js.length < fr.cells.length by omega)⟩

private theorem contBStep_empty_C1_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts col₁ : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (hsmall : ∀ i < pts.length,
      ((List.range pts.length).filter fun k =>
        decide (col₁.getD k 0 = col₁.getD i 0)).length ≤ t) :
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let leaf : SoJLeaf := applyWraps fr.deg w' (SoJLeaf.ofPart (SoJPartData.ofColoring fr.deg pts
      ((List.range fr.deg).map fun u => if decide (u ∈ pts) then col₁.getD (pts.idxOf u) 0 else 0)))
    !leaf.isJohnson = true ∧
      ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) := by
  have hw' := hinv.wrap_valid.cons_piece hpts_sub
    (by rw [card_sdiff_of_subset hpts_sub, card_setOf_of_nodup hpts_nd hpts_lt]
        have := hinv.bInv.v₁_le
        omega)
    (D := fr.points.filter fun u => !(decide (u ∈ pts))) (by ext x; simp [mem_setOf])
  refine ⟨by simp [applyWraps], hw' _ ?_⟩
  change IsColoredPartition (setOf fr.deg pts) t (SoJPartData.toColoredPartitionAt fr.deg _)
  rw [SoJPartData.toColoredPartitionAt_ofColoring]
  refine isColoredPartition_ofColoring fun x hx => ?_
  have hxpts : x.val ∈ pts := mem_setOf.mp hx
  have hidx_lt : pts.idxOf x.val < pts.length := List.idxOf_lt_length_iff.mpr hxpts
  have hle_i := hsmall (pts.idxOf x.val) hidx_lt
  refine (Finset.card_le_card_of_injOn (fun y => pts.idxOf y.val) (fun y hy => ?_)
    (fun y₁ hy₁ y₂ hy₂ heq => Fin.ext (by
      have h1 := List.idxOf_lt_length_iff.mpr (mem_setOf.mp (mem_filter.mp hy₁).1)
      have h2 := List.idxOf_lt_length_iff.mpr (mem_setOf.mp (mem_filter.mp hy₂).1)
      dsimp only at heq
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
      simp [heq]))).trans (by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hle_i
        exact hle_i)
  obtain ⟨hypts, hycol⟩ := mem_filter.mp hy
  have hy_lt : pts.idxOf y.val < pts.length := List.idxOf_lt_length_iff.mpr (mem_setOf.mp hypts)
  have hget (w : Fin fr.deg) (hw : w.val ∈ pts) :
      (((List.range fr.deg).map fun u =>
        if decide (u ∈ pts) then col₁.getD (pts.idxOf u) 0 else 0)).getD w.val 0 =
        col₁.getD (pts.idxOf w.val) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [w.isLt]), List.getElem_map, List.getElem_range,
      ite_eq_left (decide_eq_true hw)]
  rw [hget y (mem_setOf.mp hypts), hget x hxpts] at hycol
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hy_lt,
    decide_eq_true hycol⟩)

private theorem contBStep_nonconst_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points)
    {Y : PairColoring} (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C)
    {C₁Idx C₂ : List ℕ} (hC₁_nd : C₁Idx.Nodup) (hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length)
    (hC₁_big : t < C₁Idx.length) (hC₂_nd : C₂.Nodup) (hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length)
    (hC₂_big : 2 * fr.cells.length / 3 < C₂.length)
    {i₀ j₀ : ℕ}
    (hmemC₁ : ∀ i < pts.length, i ∈ C₁Idx ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i i =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i₀ i₀)
    (hmemC₂ : ∀ j < fr.cells.length, j ∈ C₂ ↔
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j) (pts.length + j) =
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor (pts.length + j₀) (pts.length + j₀))
    (hconst : ∃ i ∈ C₁Idx, ∃ j ∈ C₂, ∃ i' ∈ C₁Idx, ∃ j' ∈ C₂,
      (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i (pts.length + j) ≠
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor i' (pts.length + j')) :
    let out := cohSojStep fr wraps pts (wl2Stabilize (buildCodeColoring fr pts Y))
      C₁Idx (C₂.map (pts.length + ·))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  have hncl := contBStep_not_isClique (pts := pts) hY_n hY_coh hCt hCcls hnc
    hC₂_nd hC₂_lt hC₂_big fun j hj j' hj' =>
    ((hmemC₂ j (hC₂_lt j hj)).mp hj).trans ((hmemC₂ j' (hC₂_lt j' hj')).mp hj').symm
  exact cohSojStep_spec hinv hpts_nd hpts_lt hpts_sub (wl2Stabilize_numVerts _)
    hC₁_nd hC₁_lt hC₁_big (hC₂_nd.map fun _ _ e => by omega)
    (fun _ hu => by
      obtain ⟨_, _, e⟩ := List.mem_map.mp hu
      omega)
    (fun _ hu => by
      obtain ⟨j, hj, e⟩ := List.mem_map.mp hu
      have := hC₂_lt j hj
      omega)
    (contBStep_cohHyp hC₁_lt hC₂_lt hmemC₁ hmemC₂ hconst hncl)

private theorem contBStep_large_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length)
    {Y : PairColoring} (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C)
    {j₀ : ℕ} (hj₀ : j₀ < fr.cells.length)
    (hbig₂ : 2 * fr.cells.length / 3 < ((List.range fr.cells.length).filter fun k =>
      decide (((List.range fr.cells.length).map fun j =>
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
          (pts.length + j) (pts.length + j)).getD k 0 =
        ((List.range fr.cells.length).map fun j =>
        (wl2Stabilize (buildCodeColoring fr pts Y)).getColor
          (pts.length + j) (pts.length + j)).getD j₀ 0)).length) :
    let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
    let col₁ := (List.range pts.length).map fun i => cQ.getColor i i
    let col₂ := (List.range fr.cells.length).map fun j =>
      cQ.getColor (pts.length + j) (pts.length + j)
    let C₁Idx := (List.range pts.length).filter fun i =>
      decide (fr.threshold < ((List.range pts.length).filter fun k =>
        decide (col₁.getD k 0 = col₁.getD i 0)).length)
    let C₂ := (List.range fr.cells.length).filter fun j =>
      decide (2 * fr.cells.length / 3 < ((List.range fr.cells.length).filter fun k =>
        decide (col₂.getD k 0 = col₂.getD j 0)).length)
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if C₁Idx.isEmpty then
        let colPts := (List.range fr.deg).map fun u =>
          if decide (u ∈ pts) then col₁.getD (pts.idxOf u) 0 else 0
        ⟨[applyWraps fr.deg w' (SoJLeaf.ofPart (SoJPartData.ofColoring fr.deg pts colPts))],
          [], false⟩
      else if C₁Idx.all fun i => C₂.all fun j => C₁Idx.all fun i' => C₂.all fun j' =>
          decide (cQ.getColor i (pts.length + j) = cQ.getColor i' (pts.length + j')) then
        let js := (List.range fr.cells.length).filter fun j => !(decide (j ∈ C₂))
        if decide (3 * js.length ≤ 2 * fr.cells.length) then
          ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
        else ⟨[], [], true⟩
      else cohSojStep fr wraps pts cQ C₁Idx (C₂.map (pts.length + ·))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  intro cQ col₁ col₂ C₁Idx C₂ w'
  have hcol₂ (j : ℕ) (hj : j < fr.cells.length) :
      col₂.getD j 0 = cQ.getColor (pts.length + j) (pts.length + j) := by
    rw [List.getD_eq_getElem _ _ (by simp [col₂, hj]), List.getElem_map, List.getElem_range]
  have hcol₁ (i : ℕ) (hi : i < pts.length) : col₁.getD i 0 = cQ.getColor i i := by
    rw [List.getD_eq_getElem _ _ (by simp [col₁, hi]), List.getElem_map, List.getElem_range]
  have hC₂_eq : C₂ = (List.range fr.cells.length).filter fun j =>
      decide (col₂.getD j 0 = col₂.getD j₀ 0) := dominant_range_filter_eq (by omega) hbig₂
  have hC₂_lt : ∀ j ∈ C₂, j < fr.cells.length := fun _ hj =>
    List.mem_range.mp (List.mem_filter.mp hj).1
  by_cases hC₁e : C₁Idx = []
  · rw [ite_eq_left (by simp only [hC₁e, List.isEmpty_nil])]
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun leaf hleaf => ?_, (fun _ h => nomatch h)⟩
    obtain rfl := List.mem_singleton.mp hleaf
    refine contBStep_empty_C1_spec hinv hpts_nd hpts_lt hpts_sub hpts_card fun i hi => ?_
    have hnot : i ∉ C₁Idx := by simp [hC₁e]
    simpa only [C₁Idx, List.mem_filter, List.mem_range, hi, true_and, decide_eq_true_eq,
      not_lt, hinv.threshold_eq] using hnot
  · rw [ite_eq_right (by simp only [List.isEmpty_iff, hC₁e, not_false_eq_true])]
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil C₁Idx hC₁e
    have hi₀_lt : i₀ < pts.length := List.mem_range.mp (List.mem_filter.mp hi₀).1
    have hbig₁ : t < ((List.range pts.length).filter fun k =>
        decide (col₁.getD k 0 = col₁.getD i₀ 0)).length :=
      hinv.threshold_eq ▸ of_decide_eq_true (List.mem_filter.mp hi₀).2
    have hpts_le : pts.length ≤ 2 * t :=
      card_setOf_of_nodup hpts_nd hpts_lt ▸ (card_le_card hpts_sub).trans hinv.bInv.v₁_le
    have hC₁_eq : C₁Idx = (List.range pts.length).filter fun i =>
        decide (col₁.getD i 0 = col₁.getD i₀ 0) := by
      simpa only [C₁Idx, hinv.threshold_eq] using dominant_range_filter_eq (k := t) (by omega) hbig₁
    have hC₁_lt : ∀ i ∈ C₁Idx, i < pts.length := fun _ hi =>
      List.mem_range.mp (List.mem_filter.mp hi).1
    by_cases hconst : ∀ i ∈ C₁Idx, ∀ j ∈ C₂, ∀ i' ∈ C₁Idx, ∀ j' ∈ C₂,
        cQ.getColor i (pts.length + j) = cQ.getColor i' (pts.length + j')
    · rw [ite_eq_left (by
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact hconst)]
      exact contBStep_const_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6
        (List.nodup_range.filter _) hC₁_lt (show t < C₁Idx.length from hC₁_eq ▸ hbig₁)
        (List.nodup_range.filter _) hC₂_lt
        (show 2 * fr.cells.length / 3 < C₂.length from hC₂_eq ▸ hbig₂) hconst
    · rw [ite_eq_right (by
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact hconst)]
      push Not at hconst
      have hmemC₁ (i : ℕ) (hi : i < pts.length) :
          i ∈ C₁Idx ↔ cQ.getColor i i = cQ.getColor i₀ i₀ := by
        rw [hC₁_eq, List.mem_filter, List.mem_range, decide_eq_true_eq, hcol₁ i hi, hcol₁ i₀ hi₀_lt]
        exact ⟨And.right, fun h => ⟨hi, h⟩⟩
      have hmemC₂ (j : ℕ) (hj : j < fr.cells.length) : j ∈ C₂ ↔
          cQ.getColor (pts.length + j) (pts.length + j) =
            cQ.getColor (pts.length + j₀) (pts.length + j₀) := by
        rw [hC₂_eq, List.mem_filter, List.mem_range, decide_eq_true_eq, hcol₂ j hj, hcol₂ j₀ hj₀]
        exact ⟨And.right, fun h => ⟨hj, h⟩⟩
      exact contBStep_nonconst_spec hinv hpts_nd hpts_lt hpts_sub hY_n hY_coh hCt hCcls
        hnc (List.nodup_range.filter _) hC₁_lt (show t < C₁Idx.length from hC₁_eq ▸ hbig₁)
        (List.nodup_range.filter _) hC₂_lt
        (show 2 * fr.cells.length / 3 < C₂.length from hC₂_eq ▸ hbig₂) hmemC₁ hmemC₂ hconst

/-- Complete semantic soundness for `contBStep` on a `2`-WL-stabilized code coloring
`wl2Stabilize (buildCodeColoring fr pts Y)`. -/
theorem contBStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length)
    {Y : PairColoring} (hY_n : Y.numVerts = fr.cells.length) (hY_coh : IsCoherent2 Y.toFun)
    {C : Finset (Fin fr.cells.length)} (hCt : 2 * fr.cells.length / 3 < C.card)
    (hCcls : ∀ w ∈ C, ∀ w', w' ∈ C ↔ Y.toFun (w'.cast hY_n.symm) (w'.cast hY_n.symm) =
      Y.toFun (w.cast hY_n.symm) (w.cast hY_n.symm))
    (hnc : ¬ IsClique (fun a b : Fin fr.cells.length =>
      Y.toFun (a.cast hY_n.symm) (b.cast hY_n.symm)) C) :
    let out := contBStep fr wraps pts (wl2Stabilize (buildCodeColoring fr pts Y))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  let cQ := wl2Stabilize (buildCodeColoring fr pts Y)
  let col₂ := (List.range fr.cells.length).map fun j =>
    cQ.getColor (pts.length + j) (pts.length + j)
  dsimp only [contBStep]
  by_cases hsmall : ((List.range fr.cells.length).all fun j =>
      decide (((List.range fr.cells.length).filter fun k =>
        decide (col₂.getD k 0 = col₂.getD j 0)).length ≤ 2 * fr.cells.length / 3)) = true
  · rw [ite_eq_left hsmall]
    exact pickSideThird_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6 fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp hsmall j (List.mem_range.mpr hj))
  · rw [ite_eq_right hsmall]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hsmall
    push Not at hsmall
    obtain ⟨j₀, hj₀, hbig₂⟩ := hsmall
    exact contBStep_large_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6 hY_n hY_coh
      hCt hCcls hnc hj₀ hbig₂

/-- Complete semantic soundness for `dlContStep` at any Design Lemma good list `xs`. -/
theorem dlContStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length) {d : ℕ} {W : List ℕ}
    (hWcoh : IsCoherent (decodeTupleCol fr.cells.length d fr.tupleCap W))
    {xs : List (Fin fr.cells.length)}
    (hgood : DesignGood (decodeTupleCol fr.cells.length d fr.tupleCap W)
      (2 * fr.cells.length / 3) xs) :
    let out := dlContStep fr wraps pts d W (xs.map Fin.val)
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧ ch.bip.cells.length < fr.cells.length) := by
  let s1 := skel1List fr.cells.length d fr.tupleCap W (xs.map Fin.val)
  dsimp only [dlContStep]
  cases hsmall : (List.range fr.cells.length).all fun j =>
      decide (((List.range fr.cells.length).filter fun k =>
        decide (s1.getD k 0 = s1.getD j 0)).length ≤ 2 * fr.cells.length / 3) with
  | true =>
    simp only [ite_true]
    exact pickSideThird_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6 fun j hj =>
      of_decide_eq_true (List.all_eq_true.mp hsmall j (List.mem_range.mpr hj))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hnotall : ¬ ∀ u : Fin fr.cells.length,
        (cls1 (decodeTupleCol fr.cells.length d fr.tupleCap W) xs u).card ≤
          2 * fr.cells.length / 3 := fun hall => Bool.false_ne_true (hsmall ▸
      List.all_eq_true.mpr fun j hj => decide_eq_true
        ((skel1List_fiber_length_eq_card_cls1 W xs ⟨j, List.mem_range.mp hj⟩).trans_le
          (hall ⟨j, List.mem_range.mp hj⟩)))
    obtain ⟨hlen, u₀, hu₀, hnc⟩ := (designGood_iff.mp hgood).resolve_left hnotall
    let Y := skel2PairColoring fr.cells.length d fr.tupleCap W (xs.map Fin.val)
    have hYfun : Y.toFun = skel2 (decodeTupleCol fr.cells.length d fr.tupleCap W) xs :=
      funext fun a => funext fun b => skel2PairColoring_toFun W xs a b
    have hYcoh : IsCoherent2 Y.toFun := hYfun ▸ isCoherent2_skel2 hWcoh hlen
    have hfun' : (fun a b : Fin fr.cells.length => Y.toFun (a.cast rfl) (b.cast rfl)) =
        skel2 (decodeTupleCol fr.cells.length d fr.tupleCap W) xs :=
      funext fun a => funext fun b => by
        simp only [Fin.cast_refl, hYfun]
        rfl
    exact contBStep_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6 (Y := Y) rfl hYcoh hu₀
      (fun w hw w' => by
        change w' ∈ cls1 _ xs u₀ ↔ Y.toFun w' w' = Y.toFun w w
        simp only [hYfun, mem_cls1, skel2_self] at hw ⊢
        rw [hw])
      (hfun'.symm ▸ hnc)

/-! ### 4. Ray-Chaudhuri-Wilson `bigTwins` shrink and `bipartiteSojStep` soundness -/

private noncomputable def bipStep_cellEquiv {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) :
    Fin fr.cells.length ≃ famOf fr.deg fr.cells where
  toFun i := ⟨setOf fr.deg (fr.cells.getD i.val []),
    mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ i.isLt ▸ List.getElem_mem i.isLt, rfl⟩⟩
  invFun s :=
    let c := (mem_famOf.mp s.property).choose
    ⟨fr.cells.idxOf c, List.idxOf_lt_length_iff.mpr (mem_famOf.mp s.property).choose_spec.1⟩
  left_inv i := Fin.ext (by
    dsimp only
    have hmem : setOf fr.deg (fr.cells.getD i.val []) ∈ famOf fr.deg fr.cells :=
      mem_famOf.mpr ⟨_, List.getD_eq_getElem _ _ i.isLt ▸ List.getElem_mem i.isLt, rfl⟩
    have hspec := (mem_famOf.mp hmem).choose_spec
    set c := (mem_famOf.mp hmem).choose
    have hc : fr.cells.idxOf c < fr.cells.length := List.idxOf_lt_length_iff.mpr hspec.1
    have heq : (fr.cells.map (setOf fr.deg))[fr.cells.idxOf c]'(by simpa using hc) =
        (fr.cells.map (setOf fr.deg))[i.val]'(by simp) := by
      simp only [List.getElem_map, List.getElem_idxOf hc]
      rw [← List.getD_eq_getElem _ _ i.isLt]
      exact hspec.2
    exact (List.Nodup.getElem_inj_iff hcnd).mp heq)
  right_inv s := Subtype.ext (by
    dsimp only
    have hspec := (mem_famOf.mp s.property).choose_spec
    set c := (mem_famOf.mp s.property).choose
    have hc : fr.cells.idxOf c < fr.cells.length := List.idxOf_lt_length_iff.mpr hspec.1
    rw [List.getD_eq_getElem _ _ hc, List.getElem_idxOf hc]
    exact hspec.2)

private theorem bipStep_fOf_eq {fr : BipSoJFrame} (hcnd : (fr.cells.map (setOf fr.deg)).Nodup)
    (d₁ : ℕ) (x : Fin fr.deg) :
    let eV := bipStep_cellEquiv hcnd
    ((univ : Finset (Fin fr.cells.length)).filter fun j =>
      j.val ∈ (List.range fr.cells.length).filter fun j =>
        if decide (fr.cells.length < 2 * d₁) then !(fr.edge x.val j) else fr.edge x.val j).image
      (fun j => (eV j).val) = fOf (famOf fr.deg fr.cells) fr.toRel d₁ x := by
  intro eV
  have hvc : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hcnd, List.length_map]
  ext c
  simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_filter, List.mem_range,
    fOf_eq, hvc]
  have hrel_symm (hcm : c ∈ famOf fr.deg fr.cells) :
      fr.edge x.val (eV.symm ⟨c, hcm⟩).val = fr.toRel x c := by
    have h1 := fr.toRel_cell hcnd x (eV.symm ⟨c, hcm⟩).isLt
    have h2 : setOf fr.deg (fr.cells.getD (eV.symm ⟨c, hcm⟩).val []) = c :=
      congrArg Subtype.val (eV.apply_symm_apply ⟨c, hcm⟩)
    exact (h2 ▸ h1).symm
  by_cases hc : fr.cells.length < 2 * d₁
  · simp only [hc, decide_true, ↓reduceIte, Bool.not_eq_true', mem_sdiff, mem_nbr, not_and,
      Bool.not_eq_true]
    exact ⟨fun ⟨j, ⟨_, he⟩, hjc⟩ => ⟨hjc ▸ (eV j).property, fun _ => by
        rw [← hjc]
        exact (fr.toRel_cell hcnd x j.isLt).trans he⟩,
      fun ⟨hcm, hnf⟩ => ⟨eV.symm ⟨c, hcm⟩, ⟨(eV.symm ⟨c, hcm⟩).isLt,
        (hrel_symm hcm).trans (hnf hcm)⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨c, hcm⟩)⟩⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, mem_nbr]
    exact ⟨fun ⟨j, ⟨_, he⟩, hjc⟩ => ⟨hjc ▸ (eV j).property, by
        rw [← hjc]
        exact (fr.toRel_cell hcnd x j.isLt).trans he⟩,
      fun ⟨hcm, he⟩ => ⟨eV.symm ⟨c, hcm⟩, ⟨(eV.symm ⟨c, hcm⟩).isLt,
        (hrel_symm hcm).trans he⟩, congrArg Subtype.val (eV.apply_symm_apply ⟨c, hcm⟩)⟩⟩

private theorem bipStep_daryCol_eq {fr : BipSoJFrame}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {d₁ d : ℕ}
    (hcap1 : 1 ≤ fr.tupleCap) (hcap_le : fr.cells.length ^ d ≤ fr.tupleCap) :
    let eV := bipStep_cellEquiv hcnd
    let hyperedges := ((tfDegD fr d₁).map fun x => (List.range fr.cells.length).filter fun j =>
      if decide (fr.cells.length < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
        fun a b => decide (a = b)
    ∀ x : Fin d → Fin fr.cells.length,
      decodeTupleCol fr.cells.length d fr.tupleCap
        (daryColList fr.cells.length d fr.tupleCap hyperedges) x =
      daryCol (famOf fr.deg fr.cells)
        ((tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).image
          (fOf (famOf fr.deg fr.cells) fr.toRel d₁)) d (eV ∘ x) := by
  intro eV hyperedges x
  have hpts_lt : ∀ u ∈ tfDegD fr d₁, u < fr.deg := fun u hu => hplt u (List.mem_filter.mp hu).1
  have hpts_eq : setOf fr.deg (tfDegD fr d₁) =
      tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁ :=
    setOf_tfDegD_eq hpnd hplt hcnd d₁
  have hH_nd : (hyperedges.map fun h =>
      (univ : Finset (Fin fr.cells.length)).filter fun j => j.val ∈ h).Nodup :=
    List.Nodup.map_on (fun a ha b hb heq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp ha)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp hb)
      refine List.filter_congr fun j hj => Bool.eq_iff_iff.mpr ?_
      have h1 := congrArg (⟨j, List.mem_range.mp hj⟩ ∈ ·) heq
      simpa [hj] using h1) (List.nodup_eraseDupsBy_eq _)
  let H_fin : Finset (Finset (Fin fr.cells.length)) :=
    (hyperedges.map fun h =>
      (univ : Finset (Fin fr.cells.length)).filter fun j => j.val ∈ h).toFinset
  have hH_img : H_fin.image (fun e => e.image fun j => (eV j).val) =
      (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).image
        (fOf (famOf fr.deg fr.cells) fr.toRel d₁) := by
    ext E
    simp only [H_fin, mem_image, List.mem_toFinset, List.mem_map, hyperedges,
      List.mem_eraseDupsBy_eq, ← hpts_eq, mem_setOf]
    exact ⟨fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hE⟩ =>
        ⟨⟨u, hpts_lt u hu⟩, hu, (bipStep_fOf_eq hcnd d₁ ⟨u, hpts_lt u hu⟩).symm.trans hE⟩,
      fun ⟨u, hu, hE⟩ => ⟨_, ⟨_, ⟨u.val, hu, rfl⟩, rfl⟩, (bipStep_fOf_eq hcnd d₁ u).trans hE⟩⟩
  have hinj : Function.Injective
      (fun e : Finset (Fin fr.cells.length) => e.image fun j => (eV j).val) :=
    fun e₁ e₂ heq => Finset.ext fun j => by
      have h := congrArg ((eV j).val ∈ ·) heq
      simp only [mem_image, Subtype.val_inj, eV.injective.eq_iff, exists_eq_right] at h
      exact iff_of_eq h
  rw [decodeTupleCol_daryColList hcap1 hcap_le hH_nd rfl, daryCol_eq]
  have hc1 : (univ.image fun i : Fin d => (eV (x i)).val).card = (univ.image x).card := by
    rw [show (univ.image fun i : Fin d => (eV (x i)).val) =
      (univ.image x).image (fun j => (eV j).val) by ext; simp,
      card_image_of_injective _ fun _ _ h => eV.injective (Subtype.ext h)]
  dsimp only [Function.comp_apply]
  simp only [hc1]
  split_ifs
  · congr 1
    rw [← hH_img, filter_image, card_image_of_injective _ hinj]
    congr 1
    ext e
    simp only [mem_filter, subset_iff, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine and_congr_right fun _ => ⟨fun h i hi => ⟨x i, h i hi, rfl⟩, fun h i hi => ?_⟩
    obtain ⟨j, hj, heq⟩ := h i hi
    exact eV.injective (Subtype.ext heq) ▸ hj
  · rfl

private theorem bipStep_tfDeg_injOn_nbr {fr : BipSoJFrame} {d₁ : ℕ} :
    Set.InjOn (nbr (famOf fr.deg fr.cells) fr.toRel)
      (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁) := by
  intro x hx y hy hxy
  obtain ⟨hx₁, hxtw, _⟩ := mem_tfDeg.mp (mem_coe.mp hx)
  rw [tw_eq] at hxtw
  have hmem : y ∈ bipTwinClass (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel x :=
    mem_bipTwinClass.mpr ⟨(mem_tfDeg.mp (mem_coe.mp hy)).1, fun s hs =>
      Bool.eq_iff_iff.mpr (by simpa [mem_nbr, hs] using congrArg (s ∈ ·) hxy)⟩
  obtain ⟨a, ha⟩ := card_eq_one.mp hxtw
  have hx' := self_mem_bipTwinClass (V₂ := famOf fr.deg fr.cells) (A := fr.toRel) hx₁
  rw [ha, mem_singleton] at hmem hx'
  exact hx'.trans hmem.symm

private theorem card_nbr_eq_deg {fr : BipSoJFrame} (x : Fin fr.deg) :
    (nbr (famOf fr.deg fr.cells) fr.toRel x).card = deg (famOf fr.deg fr.cells) fr.toRel x := by
  have heq : nbr (famOf fr.deg fr.cells) fr.toRel x =
      (famOf fr.deg fr.cells).filter fun s => fr.toRel x s :=
    Finset.ext fun s => by simp [mem_nbr]
  rw [heq, ← deg_eq]

private theorem bipStep_d_ge_one {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {d₁ : ℕ}
    (hd₁ : d₁ ∈ bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel)
    (hv6 : 6 ≤ fr.cells.length) :
    1 ≤ arity fr.cells.length (sOf fr.cells.length d₁) (tfDegD fr d₁).length := by
  have hvc : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hinv.cells_nodup, List.length_map]
  have hnd : (tfDegD fr d₁).Nodup := hinv.points_nodup.filter _
  have hlt : ∀ u ∈ tfDegD fr d₁, u < fr.deg := fun u hu =>
    hinv.points_lt u (List.mem_filter.mp hu).1
  have hpts_len : (tfDegD fr d₁).length =
      (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).card := by
    rw [← setOf_tfDegD_eq hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁,
      card_setOf_of_nodup hnd hlt]
  have hbd2 : 2 ≤ d₁ ∧ d₁ + 2 ≤ fr.cells.length := by
    have ht := (mem_bigDegs.mp hd₁).2
    have hle : (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).card ≤
        fr.cells.length.choose d₁ := by
      rw [← hvc, ← card_powersetCard, ← card_image_of_injOn (bipStep_tfDeg_injOn_nbr (fr := fr))]
      refine card_le_card fun _ he => ?_
      obtain ⟨w, hx, rfl⟩ := mem_image.mp he
      exact mem_powersetCard.mpr
        ⟨fun _ h => (mem_nbr.mp h).1, (card_nbr_eq_deg w).trans (mem_tfDeg.mp hx).2.2⟩
    have := hvc ▸ hinv.bInv.v_le
    by_contra hne
    have : fr.cells.length.choose d₁ ≤ max fr.cells.length 1 := by
      rcases show d₁ < 2 ∨ fr.cells.length < d₁ + 2 by omega with hlt | hlt
      · rcases (show d₁ = 0 ∨ d₁ = 1 by omega) with rfl | rfl <;> simp
      · rcases lt_trichotomy fr.cells.length d₁ with h' | h' | h'
        · rw [Nat.choose_eq_zero_of_lt h']; omega
        · rw [h']; simp
        · rw [show fr.cells.length = d₁ + 1 by omega, Nat.choose_succ_self_right]; omega
    omega
  have hs2 : 2 ≤ sOf fr.cells.length d₁ := by rw [sOf_eq]; split_ifs <;> omega
  have hclog : 0 < Nat.clog fr.cells.length (tfDegD fr d₁).length := Nat.clog_pos (by omega)
    (by have := (mem_bigDegs.mp hd₁).2; have := hvc ▸ hinv.bInv.v_le; omega)
  rw [arity_eq]
  omega

private theorem bipStep_bigTwins_card_eq {fr : BipSoJFrame}
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) {d : ℕ} {cd : List ℕ}
    {H : Finset (Finset (Finset (Fin fr.deg)))}
    (hcap1 : 1 ≤ fr.tupleCap) (hcap_le : fr.cells.length ^ d ≤ fr.tupleCap)
    (hcol_eq : ∀ x : Fin d → Fin fr.cells.length,
      decodeTupleCol fr.cells.length d fr.tupleCap cd x =
        daryCol (famOf fr.deg fr.cells) H d (bipStep_cellEquiv hcnd ∘ x)) :
    (bigTwinsList fr.cells.length d fr.tupleCap cd).length =
      (bigTwins (famOf fr.deg fr.cells) (daryCol (famOf fr.deg fr.cells) H d)).card := by
  let eV := bipStep_cellEquiv hcnd
  have hvc : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hcnd, List.length_map]
  have htw_card (u : Fin fr.cells.length) :
      (univ.filter fun w : Fin fr.cells.length =>
        IsTwin (decodeTupleCol fr.cells.length d fr.tupleCap cd) u w).card =
      (univ.filter fun w : famOf fr.deg fr.cells =>
        IsTwin (daryCol (famOf fr.deg fr.cells) H d) (eV u) w).card := by
    have hfun : decodeTupleCol fr.cells.length d fr.tupleCap cd =
        fun x => daryCol (famOf fr.deg fr.cells) H d (eV ∘ x) := funext hcol_eq
    rw [hfun]
    exact Finset.card_bij (fun w _ => eV w)
      (fun w hw => mem_filter.mpr ⟨mem_univ _, (isTwin_comp_equiv eV).mp (mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h => eV.injective h)
      (fun w hw => ⟨eV.symm w, mem_filter.mpr ⟨mem_univ _, (isTwin_comp_equiv eV).mpr
        (by simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hw).2)⟩,
        eV.apply_symm_apply w⟩)
  rw [← List.toFinset_card_of_nodup (nodup_bigTwinsList fr.cells.length d fr.tupleCap cd)]
  refine Finset.card_bij
    (fun u hu => (eV ⟨u, ((mem_bigTwinsList_iff hcap1 hcap_le cd u).mp
      (List.mem_toFinset.mp hu)).1⟩).val)
    (fun u hu => by
      obtain ⟨hult, htwu⟩ := (mem_bigTwinsList_iff hcap1 hcap_le cd u).mp (List.mem_toFinset.mp hu)
      rw [bigTwins_eq, mem_map]
      exact ⟨eV ⟨u, hult⟩, mem_filter.mpr ⟨mem_univ _, by rw [hvc, ← htw_card]; exact htwu⟩, rfl⟩)
    (fun _ _ _ _ heq => congrArg Fin.val (eV.injective (Subtype.ext heq)))
    (fun c hc => by
      rw [bigTwins_eq, mem_map] at hc
      obtain ⟨u, hu, rfl⟩ := hc
      refine ⟨(eV.symm u).val, List.mem_toFinset.mpr ((mem_bigTwinsList_iff hcap1 hcap_le cd _).mpr
        ⟨(eV.symm u).isLt, ?_⟩), by simp⟩
      have htw := (mem_filter.mp hu).2
      rw [hvc] at htw
      have hcard := htw_card (eV.symm u)
      rw [Equiv.apply_symm_apply] at hcard
      rw [Fin.eta, hcard]
      exact htw)

private theorem bipStep_bigTwins_card_lt {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {d₁ : ℕ}
    (hd₁ : d₁ ∈ bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel)
    (hJ : (tfDegD fr d₁).length ≠ fr.cells.length.choose (sOf fr.cells.length d₁))
    (hnb : ¬ IsBase t fr.cells.length) :
    let v := fr.cells.length
    let pts := tfDegD fr d₁
    let d := arity v (sOf v d₁) pts.length
    let hyperedges := (pts.map fun x => (List.range v).filter fun j =>
      if decide (v < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
        fun a b => decide (a = b)
    6 ≤ v ∧ 1 ≤ d ∧ v ^ d ≤ fr.tupleCap ∧
      (bigTwinsList v d fr.tupleCap (daryColList v d fr.tupleCap hyperedges)).length < v := by
  intro v pts d hyperedges
  have hvc : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hinv.cells_nodup, List.length_map]
  have hpts_len : pts.length =
      (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).card :=
    (card_setOf_of_nodup (hnd := (hinv.points_nodup.filter _ : pts.Nodup))
      (fun u hu => hinv.points_lt u (List.mem_filter.mp hu).1)).symm.trans
      (congrArg Finset.card (setOf_tfDegD_eq hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁))
  have htf_sub : tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁ ⊆
      setOf fr.deg fr.points := fun _ h => (mem_tfDeg.mp h).1
  have hv_le : fr.cells.length ≤ t := hvc ▸ hinv.bInv.v_le
  have hv6 : 6 ≤ fr.cells.length := by
    rw [isBase_iff] at hnb
    have hvpos : 0 < fr.cells.length := Nat.pos_of_ne_zero fun hv0 => hnb (by simp [hv0])
    have := Nat.one_le_pow 3 _ (Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < 2 * t))
    by_contra hv'
    have := Nat.pow_le_pow_left (show fr.cells.length ≤ 5 by omega) 2
    omega
  have hcap_le : v ^ d ≤ fr.tupleCap :=
    (pow_arity_le_cap (by omega) hv_le
      (hpts_len ▸ (card_le_card htf_sub).trans hinv.bInv.v₁_le)).trans hinv.cap_ge
  have hcap1 : 1 ≤ fr.tupleCap := (Nat.one_le_pow d v (by omega)).trans hcap_le
  refine ⟨hv6, bipStep_d_ge_one hinv hd₁ hv6, hcap_le, ?_⟩
  rw [bipStep_bigTwins_card_eq hinv.cells_nodup hcap1 hcap_le
    (bipStep_daryCol_eq hinv.points_nodup hinv.points_lt hinv.cells_nodup hcap1 hcap_le)]
  have hnbr_sub (x : Fin fr.deg) : nbr (famOf fr.deg fr.cells) fr.toRel x ⊆ famOf fr.deg fr.cells :=
    fun _ h => (mem_nbr.mp h).1
  have hHcard : ((tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).image
      (fOf (famOf fr.deg fr.cells) fr.toRel d₁)).card = pts.length := by
    rw [hpts_len]
    refine card_image_of_injOn fun x hx y hy hxy => bipStep_tfDeg_injOn_nbr hx hy ?_
    rw [fOf_eq, fOf_eq] at hxy
    split_ifs at hxy
    · rw [← Finset.sdiff_sdiff_eq_self (hnbr_sub x), ← Finset.sdiff_sdiff_eq_self (hnbr_sub y), hxy]
    · exact hxy
  have hlt := card_bigTwins_daryCol_lt (V₂ := famOf fr.deg fr.cells)
    (H := (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).image
      (fOf (famOf fr.deg fr.cells) fr.toRel d₁)) (s := sOf v d₁)
    (fun E hE => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hE
      rw [fOf_eq, sOf_eq, hvc]
      have hc : (nbr (famOf fr.deg fr.cells) fr.toRel x).card = d₁ :=
        (card_nbr_eq_deg x).trans (mem_tfDeg.mp hx).2.2
      split_ifs
      · exact ⟨sdiff_subset, by rw [card_sdiff_of_subset (hnbr_sub x), hvc, hc]⟩
      · exact ⟨hnbr_sub x, hc⟩)
    (by rw [hHcard, hpts_len]; have := (mem_bigDegs.mp hd₁).2; omega)
    (by rwa [hHcard, hvc])
    (by
      rw [hHcard, hvc]
      have hjL : Nat.clog v pts.length ≤ Nat.clog 2 (2 * t) :=
        (Nat.clog_anti_left (by norm_num) (by omega)).trans (Nat.clog_mono_right 2
          (hpts_len ▸ (card_le_card htf_sub).trans hinv.bInv.v₁_le))
      exact (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hjL 3)).trans_lt
        (not_le.mp ((isBase_iff t v).not.mp hnb)))
  rw [hHcard, hvc] at hlt
  exact hlt

private theorem bipStep_tfDeg_twinFree {fr : BipSoJFrame} {d₁ : ℕ}
    (hpnd : fr.points.Nodup) (hplt : ∀ u ∈ fr.points, u < fr.deg)
    (hcnd : (fr.cells.map (setOf fr.deg)).Nodup) :
    ∀ x ∈ setOf fr.deg (tfDegD fr d₁),
      bipTwinClass (setOf fr.deg (tfDegD fr d₁)) (famOf fr.deg fr.cells) fr.toRel x = {x} := by
  intro x hx
  rw [setOf_tfDegD_eq hpnd hplt hcnd d₁] at hx ⊢
  obtain ⟨hx₁, hxtw, _⟩ := mem_tfDeg.mp hx
  rw [tw_eq] at hxtw
  obtain ⟨a, ha⟩ := card_eq_one.mp hxtw
  have hxa : x = a := mem_singleton.mp (ha ▸ self_mem_bipTwinClass hx₁)
  exact Subset.antisymm (fun _ hy => let ⟨hy₁, hy₂⟩ := mem_bipTwinClass.mp hy
    mem_singleton.mpr ((mem_singleton.mp (ha ▸ mem_bipTwinClass.mpr
      ⟨(mem_tfDeg.mp hy₁).1, hy₂⟩)).trans hxa.symm))
    (singleton_subset_iff.mpr (self_mem_bipTwinClass hx))

private theorem bipStep_johnson_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps)
    (hbd : (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).Nonempty)
    (hJ : (tfDegD fr ((bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells)
        fr.toRel).min' hbd)).length =
      fr.cells.length.choose (sOf fr.cells.length
        ((bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).min' hbd))) :
    let d₁ := (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).min' hbd
    let leaf := applyWraps fr.deg wraps (SoJLeaf.ofJohnson (johnsonData fr (tfDegD fr d₁) d₁))
    ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
      (leaf.isJohnson = true →
        ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
          Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier) := by
  intro d₁
  have hnd : (tfDegD fr d₁).Nodup := hinv.points_nodup.filter _
  have hlt : ∀ u ∈ tfDegD fr d₁, u < fr.deg := fun u hu =>
    hinv.points_lt u (List.mem_filter.mp hu).1
  have hpts_eq : setOf fr.deg (tfDegD fr d₁) =
      tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁ :=
    setOf_tfDegD_eq hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁
  have hpts_sub : setOf fr.deg (tfDegD fr d₁) ⊆ setOf fr.deg fr.points :=
    hpts_eq ▸ fun _ h => (mem_tfDeg.mp h).1
  have hvc : (famOf fr.deg fr.cells).card = fr.cells.length := by
    rw [famOf, List.toFinset_card_of_nodup hinv.cells_nodup, List.length_map]
  have hbv := (bsoj_valid hinv.bInv).2
  rw [bsoj_eq, bstep_eq, dite_eq_left hbd] at hbv
  dsimp only at hbv
  have hJ' : (tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁).card =
      (famOf fr.deg fr.cells).card.choose (sOf (famOf fr.deg fr.cells).card d₁) := by
    rw [← hpts_eq, card_setOf_of_nodup hnd hlt, hvc]
    exact hJ
  rw [ite_eq_left hJ'] at hbv
  have htr : IsCellJohnson (setOf fr.deg fr.points) t
      (SoJJohnsonData.toCellJohnsonAt fr.deg (johnsonData fr (tfDegD fr d₁) d₁)) := by
    rw [toCellJohnsonAt_johnsonData hinv.cells_nodup (tfDegD fr d₁) d₁, hpts_eq]
    exact hbv.trim
  refine ⟨hinv.wrap_valid (SoJLeaf.ofJohnson (johnsonData fr (tfDegD fr d₁) d₁)) htr,
    fun _ a ha => ?_⟩
  simp only [applyWraps, SoJLeaf.ofJohnson] at ha ⊢
  exact (hinv.cells_disj_points a ha).mono_right hpts_sub

private theorem bipStep_design_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    (hv6 : 6 ≤ fr.cells.length) {d : ℕ} (hd_ge : 1 ≤ d)
    (hcap_le : fr.cells.length ^ d ≤ fr.tupleCap) {cd : List ℕ}
    (hbt : bigTwinsList fr.cells.length d fr.tupleCap cd = []) :
    let v := fr.cells.length
    let W := wlKStabilizeCapped v d fr.tupleCap cd
    let out := mergeStepOuts ((goodListCapped v d fr.tupleCap (2 * v / 3) W).map
      (dlContStep fr wraps pts d W))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length < fr.cells.length) := by
  intro v W
  have hcap1 : 1 ≤ fr.tupleCap := (Nat.one_le_pow d v (by omega)).trans hcap_le
  let goods := goodListCapped v d fr.tupleCap (2 * v / 3) W
  have hWcoh := isCoherent_wlKStabilizeCapped hcap1 hcap_le cd
  have hgoods_ne : goods ≠ [] := by
    obtain ⟨xs, _, hxs_g⟩ := design_lemma (V := Fin v) (t := 2 * v / 3) hWcoh
      (by rw [Fintype.card_fin]; omega) fun T hT => by
        rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
        · simp
        · have hnot := (mem_bigTwinsList_iff hcap1 hcap_le cd u.val).not.mp
            (List.eq_nil_iff_forall_not_mem.mp hbt u.val)
          have hsmall : 2 * (univ.filter fun w : Fin v =>
              IsTwin (decodeTupleCol v d fr.tupleCap cd) u w).card ≤ v :=
            by_contra fun hlt' => hnot ⟨u.isLt, by simpa only [Fin.eta] using not_le.mp hlt'⟩
          have hle := card_le_card (show T ⊆ univ.filter fun w : Fin v =>
              IsTwin (decodeTupleCol v d fr.tupleCap cd) u w from fun w hw =>
            mem_filter.mpr ⟨mem_univ _, (isTwin_stableTupleWL_iff _ u w).mp (isTwin_iff.mpr fun y =>
              (wlKStabilizeCapped_ker_eq_stableTupleWL hcap1 hcap_le cd _ _).mp
                (isTwin_iff.mp (hT u hu w hw) y))⟩)
          omega
    exact List.ne_nil_of_mem
      ((mem_goodListCapped_iff (by omega) hcap_le W xs).mpr ⟨by omega, hxs_g⟩)
  have hdl (xs' : List ℕ) (hxs' : xs' ∈ goods) :
      let out := dlContStep fr wraps pts d W xs'
      out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
        (∀ leaf ∈ out.leaves, !leaf.isJohnson = true ∧
          ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg))) ∧
        (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧
          BipFrameInv t ch.bip ch.wraps ∧ 3 * ch.bip.cells.length ≤ 2 * fr.cells.length ∧
          ch.bip.cells.length < fr.cells.length) := by
    obtain ⟨_, hlt_all⟩ :=
      (mem_tuplesLtCapped_iff (by omega) hcap_le).mp (List.mem_filter.mp hxs').1
    let xs : List (Fin v) := xs'.pmap Fin.mk hlt_all
    have hmap : xs.map Fin.val = xs' := by simp [xs, List.map_pmap]
    rw [← hmap]
    exact dlContStep_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6 hWcoh
      ((mem_goodListCapped_iff (by omega) hcap_le W xs).mp (hmap.symm ▸ hxs')).2
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil goods hgoods_ne
  refine ⟨(mergeStepOuts_failed_eq_false_iff _).mpr ⟨by change goods.map _ ≠ []; simp [hgoods_ne],
      fun o ho => let ⟨xs', hxs', e⟩ := List.mem_map.mp ho
      e ▸ (hdl xs' hxs').1⟩, ?_, fun leaf hleaf => ?_, fun ch hch => ?_⟩
  · rcases (hdl x₀ hx₀).2.1 with h1 | h2
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h1
      exact Or.inl (List.ne_nil_of_mem (mem_mergeStepOuts_leaves.mpr
        ⟨dlContStep fr wraps pts d W x₀, List.mem_map_of_mem hx₀, hl⟩))
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h2
      exact Or.inr (List.ne_nil_of_mem (mem_mergeStepOuts_children.mpr
        ⟨dlContStep fr wraps pts d W x₀, List.mem_map_of_mem hx₀, hc⟩))
  · obtain ⟨_, ho, hl⟩ := mem_mergeStepOuts_leaves.mp hleaf
    obtain ⟨xs', hxs', rfl⟩ := List.mem_map.mp ho
    have h := (hdl xs' hxs').2.2.1 leaf hl
    exact ⟨h.2, fun hj => by simp [hj] at h⟩
  · obtain ⟨_, ho, hc⟩ := mem_mergeStepOuts_children.mp hch
    obtain ⟨xs', hxs', rfl⟩ := List.mem_map.mp ho
    have h := (hdl xs' hxs').2.2.2 ch hc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem bipStep_bigTwins_shrink_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {pts : List ℕ}
    (hpts_nd : pts.Nodup) (hpts_lt : ∀ u ∈ pts, u < fr.deg)
    (hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points) (hpts_card : t < pts.length)
    (htf : ∀ x ∈ setOf fr.deg pts,
      bipTwinClass (setOf fr.deg pts) (famOf fr.deg fr.cells) fr.toRel x = {x})
    {d : ℕ} {cd : List ℕ}
    (hbt : bigTwinsList fr.cells.length d fr.tupleCap cd ≠ [])
    (hbig_lt : (bigTwinsList fr.cells.length d fr.tupleCap cd).length < fr.cells.length) :
    let bigTw := bigTwinsList fr.cells.length d fr.tupleCap cd
    let js := pickSideData fr pts bigTw
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if decide (js.length < fr.cells.length) then
        ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
      else ⟨[], [], true⟩
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length < fr.cells.length) := by
  intro bigTw js w'
  have hbt_lt : ∀ j ∈ bigTw, j < fr.cells.length := fun _ hj =>
    List.mem_range.mp (List.mem_filter.mp hj).1
  obtain ⟨hjs_nd, hjs_lt, hjs_len⟩ :=
    pickSideData_nodup_lt fr pts (nodup_bigTwinsList _ _ _ cd) hbt_lt
  change js.length = bigTw.length ∨ js.length = fr.cells.length - bigTw.length at hjs_len
  change bigTw.length < fr.cells.length at hbig_lt
  have hbt_pos : 0 < bigTw.length := List.length_pos_iff.mpr hbt
  have hlt_v : js.length < fr.cells.length := by rcases hjs_len with e | e <;> omega
  dsimp only
  rw [ite_eq_left (decide_eq_true hlt_v)]
  refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun ch hch => ?_⟩
  obtain rfl := List.mem_singleton.mp hch
  exact ⟨rfl, rfl,
    restrictBipFrame_bInv hinv hpts_nd hpts_lt hpts_sub hpts_card hjs_nd hjs_lt
      (pickSideData_twin_bound hinv.cells_nodup hpts_nd hpts_lt htf hbt_lt),
    by simpa only [restrictBipFrame, List.length_map] using hlt_v⟩

private theorem bipStep_dary_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) {d₁ : ℕ}
    (hd₁_mem : d₁ ∈ bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel)
    (hJ : (tfDegD fr d₁).length ≠ fr.cells.length.choose (sOf fr.cells.length d₁))
    (hb : ¬ IsBase t fr.cells.length) :
    let pts := tfDegD fr d₁
    let v := fr.cells.length
    let d := arityD v (sOfD v d₁) pts.length
    let hyperedges := (pts.map fun x => (List.range v).filter fun j =>
      if decide (v < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
      fun a b => decide (a = b)
    let cd := daryColList v d fr.tupleCap hyperedges
    let bigTw := bigTwinsList v d fr.tupleCap cd
    let w' : SoJWrapState :=
      { wraps with pieces := (fr.points.filter fun u => !(decide (u ∈ pts))) :: wraps.pieces }
    let out : SoJStepOut :=
      if !bigTw.isEmpty then
        let js := pickSideData fr pts bigTw
        if decide (js.length < v) then
          ⟨[], [⟨1, default, restrictBipFrame fr pts js, w', [], []⟩], false⟩
        else ⟨[], [], true⟩
      else
        let W := wlKStabilizeCapped v d fr.tupleCap cd
        mergeStepOuts ((goodListCapped v d fr.tupleCap (2 * v / 3) W).map
          (dlContStep fr wraps pts d W))
    out.failed = false ∧ (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children, ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
        ch.bip.cells.length < fr.cells.length) := by
  intro pts v
  have hpts_nd : pts.Nodup := hinv.points_nodup.filter _
  have hpts_lt : ∀ u ∈ pts, u < fr.deg := fun u hu => hinv.points_lt u (List.mem_filter.mp hu).1
  have hpts_eq : setOf fr.deg pts =
      tfDeg (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel d₁ :=
    setOf_tfDegD_eq hinv.points_nodup hinv.points_lt hinv.cells_nodup d₁
  have hpts_sub : setOf fr.deg pts ⊆ setOf fr.deg fr.points :=
    hpts_eq ▸ fun _ h => (mem_tfDeg.mp h).1
  have hpts_card : t < pts.length :=
    (card_setOf_of_nodup hpts_nd hpts_lt).symm ▸ hpts_eq ▸ (mem_bigDegs.mp hd₁_mem).2
  have htf := bipStep_tfDeg_twinFree (d₁ := d₁) hinv.points_nodup hinv.points_lt hinv.cells_nodup
  obtain ⟨hv6, hd_ge, hcap_le, hbig_lt⟩ := bipStep_bigTwins_card_lt hinv hd₁_mem hJ hb
  dsimp only
  simp only [sOfD_eq, arityD_eq]
  let cd := daryColList fr.cells.length
    (arity fr.cells.length (sOf fr.cells.length d₁) pts.length) fr.tupleCap
    ((pts.map fun x => (List.range fr.cells.length).filter fun j =>
      if decide (fr.cells.length < 2 * d₁) then !(fr.edge x j) else fr.edge x j).eraseDupsBy
      fun a b => decide (a = b))
  let bigTw := bigTwinsList fr.cells.length
    (arity fr.cells.length (sOf fr.cells.length d₁) pts.length) fr.tupleCap cd
  by_cases hbt : bigTw ≠ []
  · rw [ite_eq_left (by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact fun h => hbt (List.isEmpty_iff.mp h))]
    exact bipStep_bigTwins_shrink_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hbt hbig_lt
  · push Not at hbt
    rw [ite_eq_right (by
      rw [Bool.not_eq_true']
      exact fun h => Bool.false_ne_true (h.symm.trans (List.isEmpty_iff.mpr hbt)))]
    exact bipStep_design_spec hinv hpts_nd hpts_lt hpts_sub hpts_card htf hv6 hd_ge hcap_le hbt

/-- Complete semantic soundness for `bipartiteSojStep` (`kind = 1`), covering all five branches
of `Bipartite.bstep` including trimmed Johnson-leaf cell-carrier disjointness and strict measure
decrease on every spawned child frame. -/
theorem bipartiteSojStep_spec {t : ℕ} {fr : BipSoJFrame} {wraps : SoJWrapState}
    (hinv : BipFrameInv t fr wraps) :
    let out := bipartiteSojStep fr wraps
    out.failed = false ∧
      (out.leaves ≠ [] ∨ out.children ≠ []) ∧
      (∀ leaf ∈ out.leaves,
        ValidOut (univ : Finset (Fin fr.deg)) t (some (leaf.toSplitJohnsonOutAt fr.deg)) ∧
        (leaf.isJohnson = true →
          ∀ a ∈ (leaf.johnson.toCellJohnsonAt fr.deg).cells,
            Disjoint a (leaf.johnson.toCellJohnsonAt fr.deg).carrier)) ∧
      (∀ ch ∈ out.children,
        (ch.kind = 1 ∧ ch.bip.deg = fr.deg ∧ BipFrameInv t ch.bip ch.wraps ∧
          ch.bip.cells.length < fr.cells.length) ∨
        (ch.kind = 2 ∧ ch.bip = fr ∧ ch.wraps = wraps ∧ ch.enumRest.Nodup ∧
          (ch.enumPrefix ++ ch.enumRest).Perm (List.range fr.cells.length))) := by
  have hbd_eq : (bigDegsD fr).toFinset =
      bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel := by
    ext d
    simp only [List.mem_toFinset,
      mem_bigDegsD_iff hinv.points_nodup hinv.points_lt hinv.cells_nodup, hinv.threshold_eq]
  dsimp only [bipartiteSojStep]
  by_cases hbd : (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).Nonempty
  · have hbd_ne : bigDegsD fr ≠ [] := fun h => hbd.ne_empty (hbd_eq.symm.trans (by simp [h]))
    rw [ite_eq_right (by simp [hbd_ne])]
    set d₁ := (bigDegs t (setOf fr.deg fr.points) (famOf fr.deg fr.cells) fr.toRel).min' hbd
    have hd₁_eq : minNatList (bigDegsD fr) = d₁ :=
      (minNatList_eq_min' (hbd_eq.symm ▸ hbd)).trans (le_antisymm
        (Finset.min'_le _ _ (by rw [hbd_eq]; exact Finset.min'_mem _ hbd))
        (Finset.min'_le _ _
          ((Finset.ext_iff.mp hbd_eq _).mp (Finset.min'_mem _ (hbd_eq.symm ▸ hbd)))))
    rw [hd₁_eq]
    by_cases hJ : (tfDegD fr d₁).length = fr.cells.length.choose (sOf fr.cells.length d₁)
    · rw [ite_eq_left (by simp [sOfD_eq, chooseEqD_eq_true_iff, hJ])]
      refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun _ h => ?_, (fun _ h => nomatch h)⟩
      exact List.mem_singleton.mp h ▸ bipStep_johnson_spec hinv hbd hJ
    · rw [ite_eq_right (by simp [sOfD_eq, chooseEqD_eq_true_iff, hJ])]
      by_cases hb : IsBase t fr.cells.length
      · rw [ite_eq_left (by simp [hinv.threshold_eq, isBaseD_eq_true_iff, hb])]
        refine ⟨rfl, Or.inr (List.cons_ne_nil _ _), (fun _ h => nomatch h), fun ch hch => ?_⟩
        obtain rfl := List.mem_singleton.mp hch
        exact Or.inr ⟨rfl, rfl, rfl, List.nodup_range, by simp⟩
      · rw [ite_eq_right (by simp [hinv.threshold_eq, isBaseD_eq_true_iff, hb])]
        have h := bipStep_dary_spec hinv (min'_mem _ hbd) hJ hb
        exact ⟨h.1, h.2.1, h.2.2.1, fun ch hch => Or.inl (h.2.2.2 ch hch)⟩
  · have hbd_e : bigDegsD fr = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd =>
      hbd ⟨d, hbd_eq ▸ List.mem_toFinset.mpr hd⟩
    rw [ite_eq_left (by simp [hbd_e])]
    refine ⟨rfl, Or.inl (List.cons_ne_nil _ _), fun leaf hleaf => ?_, (fun _ h => nomatch h)⟩
    obtain rfl := List.mem_singleton.mp hleaf
    have hval := isColoredPartition_twinPartData hinv.points_nodup hinv.points_lt hinv.cells_nodup
      (hinv.threshold_eq.symm ▸ hinv.bInv.twin_le) hbd_e
    exact ⟨hinv.wrap_valid (SoJLeaf.ofPart (twinPartData fr)) (hinv.threshold_eq ▸ hval),
      fun hj => by simp [applyWraps] at hj⟩

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
