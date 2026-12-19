/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.MultipedeObstructions
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Resolved
public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Solver
import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal.WL1Bridge
import Mathlib.Data.List.GetD

/-!
# Exact completeness on `TwinAffineResolvedGI`, graph encoding, and core reduction

Proves isomorphism invariance (`isTwinAffineResolved_of_iso`), satisfiability and universal
decoding (`satisfiable_twinAffineSystem`, `verifyPermIdx_twinAffineCandidatePerm`), exact
completeness on `TwinAffineResolvedGI` and encoded multipedes
(`twinAffineGIDecide_eq_true_iff_of_twinAffineResolved`, `encodeSimpleGraph`,
`encodeSimpleGraphInducedIso`, `twinAffineGIDecide_multipedeInstance_eq_true_iff`), and the
color-uniform attachment core reduction (`exists_iso_bijOn_iff_twinAffineCore`).
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open SimpleGraph Finset Cslib.Complexity Cslib.Complexity.XORSAT.Dense Internal

/-! ### Isomorphism invariance of `IsTwinAffineResolved` -/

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
    have hcardH : (wl1Class H (e t) ∩ H.neighborFinset (e u₁)).card = 1 := by
      rw [wl1Class_inter_neighborFinset_map_iso e t u₁, Finset.card_map]
      exact hcard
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
    rw [wl1Class_inter_neighborFinset_map_iso e t u₁, Finset.card_map] at hcard
    simp only [e.map_adj_iff]
    exact hxor t ((isWL1Twin_map_iff e t).1 hwt) hcard

/-! ### Index-isomorphism context, twin pairs, satisfiability, and solution decoding -/

private structure IsoPerm (x : GraphIsomorphismInstance) where
  σ₀ : Equiv.Perm (Fin x.first.distinctVertices.length)
  hσ₀ : ∀ i j, x.second.adjIndex (σ₀ i).val (σ₀ j).val = x.first.adjIndex i.val j.val

private structure TwinPair {x : GraphIsomorphismInstance} (ctx : IsoPerm x) (tk : ℕ) where
  u₀ : Fin x.first.distinctVertices.length
  u₁ : Fin x.first.distinctVertices.length
  w₀ : Fin x.first.distinctVertices.length
  w₁ : Fin x.first.distinctVertices.length
  hTG : classVerts x.first.distinctVertices.length (jointWL1Final x).colorsG tk = [u₀.val, u₁.val]
  hTH : classVerts x.first.distinctVertices.length (jointWL1Final x).colorsH tk = [w₀.val, w₁.val]
  hne_u : u₀ ≠ u₁
  hne_w : w₀ ≠ w₁
  hadjG : x.first.adjIndex u₀.val u₁.val = true
  hadjH : x.second.adjIndex w₀.val w₁.val = true
  hcol_u0 : (jointWL1Final x).colorsG.getD u₀.val 0 = tk
  hcol_u1 : (jointWL1Final x).colorsG.getD u₁.val 0 = tk
  hor : (ctx.σ₀ u₀ = w₀ ∧ ctx.σ₀ u₁ = w₁) ∨ (ctx.σ₀ u₀ = w₁ ∧ ctx.σ₀ u₁ = w₀)

private def gadgetMatchPred (x : GraphIsomorphismInstance) (a : List Bool) (u v₀ z : ℕ) : Bool :=
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  (twinColors G n st.colorsG).all fun tk =>
    let TG := classVerts n st.colorsG tk
    let TH := classVerts n st.colorsH tk
    let u₀ := TG.getD 0 0
    let u₁ := TG.getD 1 0
    let w₁ := TH.getD 1 0
    if G.adjIndex v₀ u₀ != G.adjIndex v₀ u₁ then
      H.adjIndex z w₁ == (G.adjIndex u u₁ ^^ a.getD u₀ false)
    else true

private theorem IsoPerm.equivariant {x : GraphIsomorphismInstance} (ctx : IsoPerm x)
    (i : Fin x.first.distinctVertices.length) :
    (jointWL1Final x).colorsH.getD (ctx.σ₀ i).val 0 = (jointWL1Final x).colorsG.getD i.val 0 :=
  jointWL1Final_equivariant ctx.σ₀ ctx.hσ₀ i

private theorem IsoPerm.colorsH_mem_iff {x : GraphIsomorphismInstance} (ctx : IsoPerm x) (k w : ℕ) :
    w ∈ classVerts x.first.distinctVertices.length (jointWL1Final x).colorsH k ↔
      ∃ i : Fin x.first.distinctVertices.length, (ctx.σ₀ i).val = w ∧
        i.val ∈ classVerts x.first.distinctVertices.length (jointWL1Final x).colorsG k := by
  simp only [mem_classVerts_iff]
  refine ⟨fun ⟨hw, hcol⟩ => ?_,
    fun ⟨i, hi, _, hcol⟩ => ⟨hi ▸ (ctx.σ₀ i).isLt, hi ▸ (ctx.equivariant i).trans hcol⟩⟩
  let i := ctx.σ₀.symm ⟨w, hw⟩
  have hval : (ctx.σ₀ i).val = w := congrArg Fin.val (ctx.σ₀.apply_symm_apply _)
  refine ⟨i, hval, i.isLt, ?_⟩
  rw [← ctx.equivariant i, hval, hcol]

private theorem IsoPerm.colorsH_length {x : GraphIsomorphismInstance} (ctx : IsoPerm x) (k : ℕ) :
    (classVerts x.first.distinctVertices.length (jointWL1Final x).colorsH k).length =
      (classVerts x.first.distinctVertices.length (jointWL1Final x).colorsG k).length := by
  simp only [classVerts, ← List.countP_eq_length_filter, countP_range_eq_card_filter,
    decide_eq_true_eq]
  refine Finset.card_bij (fun j _ => ctx.σ₀.symm j)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [← ctx.equivariant (ctx.σ₀.symm j), ctx.σ₀.apply_symm_apply])
    (fun _ _ _ _ h => ctx.σ₀.symm.injective h)
    (fun j hj => ⟨ctx.σ₀ j, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [ctx.equivariant j], ctx.σ₀.symm_apply_apply j⟩)

private theorem IsoPerm.exists_twinPair {x : GraphIsomorphismInstance} (ctx : IsoPerm x) {tk : ℕ}
    (htk : isTwinColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG tk = true) :
    Nonempty (TwinPair ctx tk) := by
  let n := x.first.distinctVertices.length
  let st := jointWL1Final x
  have hndG : (classVerts n st.colorsG tk).Nodup := List.nodup_range.filter _
  have hndH : (classVerts n st.colorsH tk).Nodup := List.nodup_range.filter _
  simp only [isTwinColor, Bool.and_eq_true, decide_eq_true_eq] at htk
  obtain ⟨a, b, hTG⟩ := list_length_eq_two htk.1
  obtain ⟨c, d, hTH⟩ := list_length_eq_two ((ctx.colorsH_length tk).trans htk.1)
  have hm_a := mem_classVerts_iff.1 (hTG.symm ▸ List.mem_cons_self ..)
  have hm_b := mem_classVerts_iff.1 (hTG.symm ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
  have hm_c := mem_classVerts_iff.1 (hTH.symm ▸ List.mem_cons_self ..)
  have hm_d := mem_classVerts_iff.1 (hTH.symm ▸ List.mem_cons_of_mem c (List.mem_cons_self ..))
  let u₀ : Fin n := ⟨a, hm_a.1⟩
  let u₁ : Fin n := ⟨b, hm_b.1⟩
  let w₀ : Fin n := ⟨c, hm_c.1⟩
  let w₁ : Fin n := ⟨d, hm_d.1⟩
  have hne_u : u₀ ≠ u₁ := fun h =>
    (List.nodup_cons.1 (hTG ▸ hndG)).1 (List.mem_singleton.2 (congrArg Fin.val h))
  have hne_w : w₀ ≠ w₁ := fun h =>
    (List.nodup_cons.1 (hTH ▸ hndH)).1 (List.mem_singleton.2 (congrArg Fin.val h))
  have hadjG : x.first.adjIndex u₀.val u₁.val = true := by
    have h := htk.2
    rwa [hTG] at h
  have hs_mem (u : Fin n) (hu : u.val ∈ [a, b]) : ctx.σ₀ u = w₀ ∨ ctx.σ₀ u = w₁ := by
    have hm : (ctx.σ₀ u).val ∈ [c, d] :=
      hTH ▸ (ctx.colorsH_mem_iff tk _).2 ⟨u, rfl, hTG.symm ▸ hu⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] using hm
  have hor : (ctx.σ₀ u₀ = w₀ ∧ ctx.σ₀ u₁ = w₁) ∨ (ctx.σ₀ u₀ = w₁ ∧ ctx.σ₀ u₁ = w₀) := by
    rcases hs_mem u₀ (List.mem_cons_self ..) with h0 | h0 <;>
      rcases hs_mem u₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h1 | h1
    · exact absurd (ctx.σ₀.injective (h0.trans h1.symm)) hne_u
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (ctx.σ₀.injective (h0.trans h1.symm)) hne_u
  have hadjH : x.second.adjIndex w₀.val w₁.val = true := by
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rwa [← h0, ← h1, ctx.hσ₀]
    · rwa [adjIndex_comm, ← h0, ← h1, ctx.hσ₀]
  exact ⟨⟨u₀, u₁, w₀, w₁, hTG, hTH, hne_u, hne_w, hadjG, hadjH, hm_a.2, hm_b.2, hor⟩⟩

private theorem TwinPair.equitable_G {x : GraphIsomorphismInstance} {ctx : IsoPerm x} {tk : ℕ}
    (tp : TwinPair ctx tk) {v₁ v₂ : Fin x.first.distinctVertices.length}
    (hv : (jointWL1Final x).colorsG.getD v₁.val 0 = (jointWL1Final x).colorsG.getD v₂.val 0) :
    ((x.first.adjIndex v₁.val tp.u₀.val).toNat + (x.first.adjIndex v₁.val tp.u₁.val).toNat =
      (x.first.adjIndex v₂.val tp.u₀.val).toNat + (x.first.adjIndex v₂.val tp.u₁.val).toNat) ∧
    (wl1Class x.first.induced (x.first.vertexEquiv tp.u₀) ∩
      x.first.induced.neighborFinset (x.first.vertexEquiv v₁)).card =
      (x.first.adjIndex v₁.val tp.u₀.val).toNat + (x.first.adjIndex v₁.val tp.u₁.val).toNat :=
  twinPair_equitable x.first (jointWL1Final_colorsG_eq_iff x) tp.hne_u tp.hTG hv

private theorem TwinPair.adjIndex_opp {x : GraphIsomorphismInstance} {ctx : IsoPerm x} {tk : ℕ}
    (tp : TwinPair ctx tk) {v₁ v₂ : Fin x.first.distinctVertices.length}
    (hv : (jointWL1Final x).colorsG.getD v₁.val 0 = (jointWL1Final x).colorsG.getD v₂.val 0)
    (hact : (x.first.adjIndex v₂.val tp.u₀.val != x.first.adjIndex v₂.val tp.u₁.val) = true) :
    x.first.adjIndex v₁.val tp.u₀.val = !x.first.adjIndex v₁.val tp.u₁.val :=
  bool_eq_not_of_toNat_add_eq_one
    ((tp.equitable_G hv).1.trans (bne_eq_true_iff_toNat_add_eq_one.1 hact))

private theorem TwinPair.adjIndex_w1 {x : GraphIsomorphismInstance} {ctx : IsoPerm x} {tk : ℕ}
    (tp : TwinPair ctx tk) (i : Fin x.first.distinctVertices.length)
    (hopp : x.first.adjIndex i.val tp.u₀.val = !x.first.adjIndex i.val tp.u₁.val) :
    x.second.adjIndex (ctx.σ₀ i).val tp.w₁.val =
      decide ((ctx.σ₀ tp.u₀).val = tp.w₁.val) + x.first.adjIndex i.val tp.u₁.val := by
  rw [Bool.add_eq_xor]
  rcases tp.hor with ⟨hs0, hs1⟩ | ⟨hs0, _⟩
  · rw [hs0, decide_eq_false (Fin.val_ne_of_ne tp.hne_w), Bool.false_xor, ← hs1, ctx.hσ₀]
  · rw [hs0, decide_eq_true rfl, Bool.true_xor, ← hs0, ctx.hσ₀, hopp]

private theorem IsoPerm.gadget_heads {x : GraphIsomorphismInstance} (ctx : IsoPerm x) {gk : ℕ}
    (hgk : isGadgetColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG gk = true) :
    let n := x.first.distinctVertices.length
    let st := jointWL1Final x
    (classVerts n st.colorsG gk).headD 0 ∈ classVerts n st.colorsG gk ∧
    (classVerts n st.colorsG gk).headD 0 < n ∧
    st.colorsG.getD ((classVerts n st.colorsG gk).headD 0) 0 = gk ∧
    ∃ iStar : Fin n, (ctx.σ₀ iStar).val = (classVerts n st.colorsH gk).headD 0 ∧
      iStar.val ∈ classVerts n st.colorsG gk := by
  let n := x.first.distinctVertices.length
  let st := jointWL1Final x
  have hCG_ge2 : 2 ≤ (classVerts n st.colorsG gk).length := by
    simp only [isGadgetColor, Bool.and_eq_true, decide_eq_true_eq] at hgk
    exact hgk.1
  have hCG_ne : classVerts n st.colorsG gk ≠ [] := fun h => by
    rw [h] at hCG_ge2
    cases hCG_ge2
  have hCH_ne : classVerts n st.colorsH gk ≠ [] := fun h => by
    have h2 : (classVerts n st.colorsH gk).length = (classVerts n st.colorsG gk).length :=
      ctx.colorsH_length gk
    rw [h, List.length_nil] at h2
    omega
  have hv0 := headD_mem_of_ne_nil hCG_ne
  exact ⟨hv0, (mem_classVerts_iff.1 hv0).1, (mem_classVerts_iff.1 hv0).2,
    (ctx.colorsH_mem_iff gk _).1 (headD_mem_of_ne_nil hCH_ne)⟩

/-- On any isomorphic graph pair, the extracted twin-affine linear system is satisfiable. -/
theorem satisfiable_twinAffineSystem {x : GraphIsomorphismInstance}
    (hiso : x ∈ GraphIsomorphism) :
    Satisfiable (twinAffineSystem x).width (twinAffineSystem x).rows := by
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  obtain ⟨σ₀, hσ₀⟩ := (mem_GraphIsomorphism_iff_exists_perm
    (length_distinctVertices_eq_of_mem_GraphIsomorphism hiso)).1 hiso
  let ctx : IsoPerm x := ⟨σ₀, hσ₀⟩
  let st := jointWL1Final x
  let aStar₁ : List Bool := (List.range n).map fun i =>
    let CH := classVerts n st.colorsH (st.colorsG.getD i 0)
    if hi : i < n then decide ((σ₀ ⟨i, hi⟩).val = CH.getD 1 0) else false
  let aStar₂ : List Bool := (List.range n).map fun v =>
    let CH := classVerts n st.colorsH (st.colorsG.getD v 0)
    if hv : v < n then decide ((σ₀ ⟨v, hv⟩).val = CH.headD 0) else false
  refine ⟨aStar₁ ++ aStar₂, by simp [twinAffineSystem, aStar₁, aStar₂, G, n], ?_⟩
  intro e he
  dsimp only [twinAffineSystem] at he
  obtain ⟨gk, hgk_mem, he'⟩ := List.mem_flatMap.1 he
  obtain ⟨tk, htk_filt, rfl⟩ := List.mem_map.1 he'
  simp only [List.mem_filter, twinColors, gadgetColors, List.mem_range] at hgk_mem htk_filt
  obtain ⟨tp⟩ := ctx.exists_twinPair htk_filt.1.2
  obtain ⟨_, hv0_lt, hv0_col, iStar, hiStar_eq, hiStar_mem⟩ := ctx.gadget_heads hgk_mem.2
  let v₀ := (classVerts n st.colorsG gk).headD 0
  have hact_v0 : (G.adjIndex v₀ tp.u₀.val != G.adjIndex v₀ tp.u₁.val) = true := by
    have h := htk_filt.2
    rwa [tp.hTG] at h
  rw [twinAffineEqRow_holds_iff G H st.colorsG st.colorsH gk tk tp.u₀.isLt tp.hTG tp.hTH]
  have hlen1 : aStar₁.length = n := by simp [aStar₁]
  have hbit1 : (aStar₁ ++ aStar₂).getD tp.u₀.val false = decide ((σ₀ tp.u₀).val = tp.w₁.val) := by
    have hu0_lt : tp.u₀.val < aStar₁.length := hlen1.symm ▸ tp.u₀.isLt
    rw [List.getD_append _ _ _ _ hu0_lt, List.getD_eq_getElem _ _ hu0_lt]
    dsimp only [aStar₁]
    rw [List.getElem_map, List.getElem_range, dite_eq_left tp.u₀.isLt, tp.hcol_u0, tp.hTH]
    rfl
  have hfilt : (Finset.univ.filter fun v : Fin n =>
      st.colorsG.getD v.val 0 = gk ∧ (aStar₁ ++ aStar₂).getD (n + v.val) false = true) =
      {iStar} := by
    ext v
    have hbit2 : (aStar₁ ++ aStar₂).getD (n + v.val) false =
        decide ((σ₀ v).val = (classVerts n st.colorsH (st.colorsG.getD v.val 0)).headD 0) := by
      have hv_lt : v.val < aStar₂.length := by simp [aStar₂]
      rw [List.getD_append_right _ _ _ _ (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hv_lt]
      dsimp only [aStar₂]
      rw [List.getElem_map, List.getElem_range, dite_eq_left v.isLt]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hbit2,
      decide_eq_true_eq]
    refine ⟨fun ⟨hcol, hhead⟩ => σ₀.injective (Fin.ext (by rwa [hcol, ← hiStar_eq] at hhead)), ?_⟩
    rintro rfl
    have hi_col := (mem_classVerts_iff.1 hiStar_mem).2
    exact ⟨hi_col, hi_col.symm ▸ hiStar_eq⟩
  have hiStar_opp := tp.adjIndex_opp (v₁ := iStar) (v₂ := ⟨v₀, hv0_lt⟩)
    ((mem_classVerts_iff.1 hiStar_mem).2.trans hv0_col.symm) hact_v0
  rw [hbit1, hfilt, Finset.sum_singleton, ← hiStar_eq, tp.adjIndex_w1 iStar hiStar_opp]
  exact (show ∀ s bS b₀ : Bool, s + (bS + b₀) = (b₀ != s + bS) by decide) _ _ _

private theorem twinAffineCandidatePerm_getD (x : GraphIsomorphismInstance) (a : List Bool)
    (i : Fin x.first.distinctVertices.length) :
    let n := x.first.distinctVertices.length
    let st := jointWL1Final x
    let k := st.colorsG.getD i.val 0
    let CG := classVerts n st.colorsG k
    let CH := classVerts n st.colorsH k
    (twinAffineCandidatePerm x a).getD i.val 0 =
      if decide (CG.length = 1) then CH.headD 0
      else if isTwinColor x.first n st.colorsG k then
        let u₀ := CG.getD 0 0
        if ((!decide (i.val = u₀)) ^^ a.getD u₀ false) then CH.getD 1 0 else CH.getD 0 0
      else
        (CH.find? (gadgetMatchPred x a i.val (CG.headD 0))).getD 0 := by
  change ((List.range x.first.distinctVertices.length).map _).getD i.val 0 = _
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
  rfl

private theorem twinAffineCandidatePerm_getD_of_twin {x : GraphIsomorphismInstance}
    {ctx : IsoPerm x} {tk : ℕ} (tp : TwinPair ctx tk) (a : List Bool)
    {i : Fin x.first.distinctVertices.length}
    (htk : (jointWL1Final x).colorsG.getD i.val 0 = tk)
    (ht : isTwinColor x.first x.first.distinctVertices.length (jointWL1Final x).colorsG tk = true) :
    (twinAffineCandidatePerm x a).getD i.val 0 =
      if ((!decide (i.val = tp.u₀.val)) ^^ a.getD tp.u₀.val false) then
        tp.w₁.val else tp.w₀.val := by
  have hlen2 : (classVerts x.first.distinctVertices.length
      (jointWL1Final x).colorsG tk).length = 2 := by
    rw [tp.hTG]
    rfl
  rw [twinAffineCandidatePerm_getD]
  dsimp only
  rw [htk]
  simp only [hlen2, show decide (2 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, ht]
  rw [tp.hTG, tp.hTH]
  rfl

private theorem exists_gadget_match_target {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (ctx : IsoPerm x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a)
    {u : Fin x.first.distinctVertices.length}
    (hug : isGadgetColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD u.val 0) = true) :
    let n := x.first.distinctVertices.length
    let st := jointWL1Final x
    let gk := st.colorsG.getD u.val 0
    ∃ uTarget : Fin n, uTarget.val ∈ classVerts n st.colorsG gk ∧
      gadgetMatchPred x a u.val ((classVerts n st.colorsG gk).headD 0) (ctx.σ₀ uTarget).val =
        true := by
  let G := x.first
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  let gk := st.colorsG.getD u.val 0
  let v₀ := (classVerts n st.colorsG gk).headD 0
  obtain ⟨_, hv0_lt, hv0_col, iStar, hiStar_eq, hiStar_mem⟩ := ctx.gadget_heads hug
  have hv0_ind_col := (jointWL1Final_colorsG_eq_iff x ⟨v₀, hv0_lt⟩ u).1 hv0_col
  have hv0_gad : IsWL1Gadget G.induced (G.vertexEquiv ⟨v₀, hv0_lt⟩) :=
    (isGadgetColor_iff x ⟨v₀, hv0_lt⟩).1 (by rwa [hv0_col])
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
    st.colorsG.getD v.val 0 = gk ∧ a.getD (n + v.val) false = true
  obtain ⟨wComb, hwComb_col, hwComb_adj⟩ :=
    exists_gadget_xor_sum hx hv0_gad (S.map G.vertexEquiv.toEmbedding) fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
      exact (jointWL1Final_colorsG_eq_iff x v ⟨v₀, hv0_lt⟩).1
        ((Finset.mem_filter.1 hv).2.1.trans hv0_col.symm)
  obtain ⟨uComb, rfl⟩ := G.vertexEquiv.surjective wComb
  obtain ⟨wTarget, hwTarget_col, hwTarget_xor⟩ :=
    hx.gadget_affine_closed (G.vertexEquiv u) (G.vertexEquiv iStar) (G.vertexEquiv uComb)
      ((isGadgetColor_iff x u).1 hug)
      ((jointWL1Final_colorsG_eq_iff x iStar u).1 (mem_classVerts_iff.1 hiStar_mem).2)
      (hwComb_col.trans hv0_ind_col)
  obtain ⟨uTarget, rfl⟩ := G.vertexEquiv.surjective wTarget
  have huTarget_mem : uTarget.val ∈ classVerts n st.colorsG gk :=
    mem_classVerts_iff.2 ⟨uTarget.isLt, (jointWL1Final_colorsG_eq_iff x uTarget u).2 hwTarget_col⟩
  have hadj_dec (x₁ x₂ : Fin n)
      (inst : Decidable (G.induced.Adj (G.vertexEquiv x₁) (G.vertexEquiv x₂))) :
      @decide _ inst = G.adjIndex x₁.val x₂.val := by
    rw [Bool.eq_iff_iff, @decide_eq_true_eq _ inst, Graph.induced_adj_vertexEquiv]
  refine ⟨uTarget, huTarget_mem, ?_⟩
  rw [gadgetMatchPred, List.all_eq_true]
  intro tk htk_mem
  dsimp only
  split_ifs with hact
  · obtain ⟨tp⟩ := ctx.exists_twinPair (List.mem_filter.1 htk_mem).2
    rw [tp.hTG] at hact
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hact
    rw [tp.hTH, tp.hTG, beq_iff_eq]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have ht_u1 : IsWL1Twin G.induced (G.vertexEquiv tp.u₁) :=
      (isTwinColor_iff x tp.u₁).1 (tp.hcol_u1.symm ▸ (List.mem_filter.1 htk_mem).2)
    have hcard1_v0 : (wl1Class G.induced (G.vertexEquiv tp.u₁) ∩
        G.induced.neighborFinset (G.vertexEquiv ⟨v₀, hv0_lt⟩)).card = 1 := by
      rw [wl1Class_eq_of_colorsG_eq (tp.hcol_u1.trans tp.hcol_u0.symm), (tp.equitable_G rfl).2]
      exact bne_eq_true_iff_toNat_add_eq_one.1 hact
    have hrow_mem : twinAffineEqRow G x.second n st.colorsG st.colorsH gk tk ∈
        (twinAffineSystem x).rows :=
      List.mem_flatMap.2 ⟨gk, List.mem_filter.2
        ⟨List.mem_range.2 (jointWL1_colorsG_lt x (n + n) u), hug⟩,
        List.mem_map.2 ⟨tk, List.mem_filter.2 ⟨htk_mem, by
          rw [tp.hTG]
          simpa only [List.getD_cons_zero, List.getD_cons_succ] using hact⟩, rfl⟩⟩
    have hrow_eq := (twinAffineEqRow_holds_iff G x.second st.colorsG st.colorsH gk tk
      tp.u₀.isLt tp.hTG tp.hTH a).1 (ha _ hrow_mem)
    have hcomb_bit := hwComb_adj (G.vertexEquiv tp.u₁) ht_u1 hcard1_v0
    simp only [Finset.sum_map, Equiv.toEmbedding_apply] at hcomb_bit
    rw [hadj_dec uComb tp.u₁ _, hadj_dec ⟨v₀, hv0_lt⟩ tp.u₁ _,
      Finset.sum_congr rfl fun v _ => by rw [hadj_dec v tp.u₁ _]] at hcomb_bit
    have htarg_bit := hwTarget_xor (G.vertexEquiv tp.u₁) ht_u1
      ((card_wl1Class_inter_neighborFinset_eq hv0_ind_col.symm).trans hcard1_v0)
    rw [hadj_dec uTarget tp.u₁ _, hadj_dec u tp.u₁ _, hadj_dec iStar tp.u₁ _,
      hadj_dec uComb tp.u₁ _, hcomb_bit] at htarg_bit
    rw [← hiStar_eq, tp.adjIndex_w1 iStar (tp.adjIndex_opp (v₁ := iStar) (v₂ := ⟨v₀, hv0_lt⟩)
      ((mem_classVerts_iff.1 hiStar_mem).2.trans hv0_col.symm) hact)] at hrow_eq
    rw [tp.adjIndex_w1 uTarget (tp.adjIndex_opp (v₁ := uTarget) (v₂ := ⟨v₀, hv0_lt⟩)
      ((mem_classVerts_iff.1 huTarget_mem).2.trans hv0_col.symm) hact), htarg_bit]
    exact (show ∀ s a₀ f b₀ bS bU : Bool,
      a₀ + f = (b₀ != s + bS) → s + (bU ^^ bS ^^ (b₀ + f)) = (bU ^^ a₀) by decide)
      _ _ _ _ _ _ hrow_eq
  · rfl

private theorem twinAffineCandidatePerm_gadget_spec {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (ctx : IsoPerm x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a)
    {u : Fin x.first.distinctVertices.length}
    (hug : isGadgetColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD u.val 0) = true) :
    let n := x.first.distinctVertices.length
    let st := jointWL1Final x
    (twinAffineCandidatePerm x a).getD u.val 0 ∈
      classVerts n st.colorsH (st.colorsG.getD u.val 0) ∧
    ∀ {tk : ℕ} (tp : TwinPair ctx tk),
      tk ∈ twinColors x.first n st.colorsG →
      (x.first.adjIndex ((classVerts n st.colorsG (st.colorsG.getD u.val 0)).headD 0) tp.u₀.val !=
        x.first.adjIndex ((classVerts n st.colorsG (st.colorsG.getD u.val 0)).headD 0)
          tp.u₁.val) = true →
      x.second.adjIndex ((twinAffineCandidatePerm x a).getD u.val 0) tp.w₁.val =
        (x.first.adjIndex u.val tp.u₁.val ^^ a.getD tp.u₀.val false) := by
  let n := x.first.distinctVertices.length
  let st := jointWL1Final x
  let gk := st.colorsG.getD u.val 0
  have hperm_gadget : (twinAffineCandidatePerm x a).getD u.val 0 =
      ((classVerts n st.colorsH gk).find?
        (gadgetMatchPred x a u.val ((classVerts n st.colorsG gk).headD 0))).getD 0 := by
    have hug' := hug
    simp only [isGadgetColor, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hug'
    rw [twinAffineCandidatePerm_getD]
    dsimp only
    rw [decide_eq_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_lt_two hug'.1))]
    simp only [hug'.2, Bool.false_eq_true, ↓reduceIte]
    rfl
  obtain ⟨uTarget, huTarget_mem, hpred_zT⟩ := exists_gadget_match_target hx ctx ha hug
  obtain ⟨zFound, hzFound⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨(ctx.σ₀ uTarget).val, (ctx.colorsH_mem_iff gk _).2 ⟨uTarget, rfl, huTarget_mem⟩, hpred_zT⟩)
  dsimp only
  rw [hperm_gadget, hzFound]
  refine ⟨List.mem_of_find?_eq_some hzFound, fun tp htk_mem hact => ?_⟩
  have hsp := (List.all_eq_true.1 (show gadgetMatchPred .. = true from List.find?_some hzFound)) _
    htk_mem
  rw [tp.hTG, tp.hTH] at hsp
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hsp
  rw [ite_eq_left hact, beq_iff_eq] at hsp
  exact hsp

private theorem twinAffineCandidatePerm_mem_classVerts {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (ctx : IsoPerm x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a)
    (i : Fin x.first.distinctVertices.length) :
    (twinAffineCandidatePerm x a).getD i.val 0 ∈
      classVerts x.first.distinctVertices.length (jointWL1Final x).colorsH
        ((jointWL1Final x).colorsG.getD i.val 0) := by
  let n := x.first.distinctVertices.length
  let st := jointWL1Final x
  let k := st.colorsG.getD i.val 0
  by_cases h1 : (classVerts n st.colorsG k).length = 1
  · rw [twinAffineCandidatePerm_getD]
    dsimp only
    rw [show (classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1 from h1]
    simp only [decide_true, ↓reduceIte]
    have hCH1 : (classVerts n st.colorsH k).length = 1 := (ctx.colorsH_length k).trans h1
    exact headD_mem_of_ne_nil fun h => by
      rw [h] at hCH1
      cases hCH1
  · by_cases ht : isTwinColor x.first n st.colorsG k = true
    · obtain ⟨tp⟩ := ctx.exists_twinPair ht
      rw [twinAffineCandidatePerm_getD_of_twin tp a rfl ht, tp.hTH]
      split <;> simp
    · exact (twinAffineCandidatePerm_gadget_spec hx ctx ha
        (isGadgetColor_of_len_ne_one_of_not_twin x.first i.isLt h1 ht)).1

private theorem twinAffineCandidatePerm_injective {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (ctx : IsoPerm x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a) :
    Function.Injective fun i : Fin x.first.distinctVertices.length =>
      (twinAffineCandidatePerm x a).getD i.val 0 := by
  let G := x.first
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  have hcolH (i : Fin n) :
      st.colorsH.getD ((twinAffineCandidatePerm x a).getD i.val 0) 0 = st.colorsG.getD i.val 0 :=
    (mem_classVerts_iff.1 (twinAffineCandidatePerm_mem_classVerts hx ctx ha i)).2
  intro i₁ i₂ heq_p
  dsimp only at heq_p
  have hcol_eq : st.colorsG.getD i₁.val 0 = st.colorsG.getD i₂.val 0 := by
    rw [← hcolH i₁, heq_p, hcolH i₂]
  let k := st.colorsG.getD i₁.val 0
  have hi1_CG : i₁.val ∈ classVerts n st.colorsG k := mem_classVerts_iff.2 ⟨i₁.isLt, rfl⟩
  have hi2_CG : i₂.val ∈ classVerts n st.colorsG k := mem_classVerts_iff.2 ⟨i₂.isLt, hcol_eq.symm⟩
  by_cases h1 : (classVerts n st.colorsG k).length = 1
  · exact Fin.ext (list_eq_of_mem_length_one h1 hi1_CG hi2_CG)
  · by_cases ht : isTwinColor G n st.colorsG k = true
    · obtain ⟨tp⟩ := ctx.exists_twinPair ht
      rw [twinAffineCandidatePerm_getD_of_twin tp a rfl ht,
        twinAffineCandidatePerm_getD_of_twin tp a hcol_eq.symm ht] at heq_p
      rw [tp.hTG] at hi1_CG hi2_CG
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi1_CG hi2_CG
      have hite (b : Bool) : (if b then tp.w₁.val else tp.w₀.val) ≠
          if !b then tp.w₁.val else tp.w₀.val :=
        Bool.casesOn b (Fin.val_ne_of_ne tp.hne_w) (Fin.val_ne_of_ne tp.hne_w.symm)
      rcases hi1_CG with h1a | h1b <;> rcases hi2_CG with h2a | h2b
      · exact Fin.ext (h1a.trans h2a.symm)
      · rw [h1a, h2b, decide_eq_true rfl, decide_eq_false (Fin.val_ne_of_ne tp.hne_u.symm),
          Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_xor] at heq_p
        exact absurd heq_p (hite _)
      · rw [h1b, h2a, decide_eq_true rfl, decide_eq_false (Fin.val_ne_of_ne tp.hne_u.symm),
          Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_xor] at heq_p
        exact absurd heq_p.symm (hite _)
      · exact Fin.ext (h1b.trans h2b.symm)
    · have hug1 := isGadgetColor_of_len_ne_one_of_not_twin G i₁.isLt h1 ht
      have hug2 : isGadgetColor G n st.colorsG (st.colorsG.getD i₂.val 0) = true := hcol_eq ▸ hug1
      apply G.vertexEquiv.injective
      refine hx.gadget_twin_inj (G.vertexEquiv i₁) (G.vertexEquiv i₂)
        ((isGadgetColor_iff x i₁).1 hug1) ((jointWL1Final_colorsG_eq_iff x i₂ i₁).1 hcol_eq.symm)
        fun t ht_ind hcard1 => ?_
      obtain ⟨jt, rfl⟩ := G.vertexEquiv.surjective t
      have htk := (isTwinColor_iff x jt).2 ht_ind
      obtain ⟨tp⟩ := ctx.exists_twinPair htk
      have htk_mem : st.colorsG.getD jt.val 0 ∈ twinColors G n st.colorsG :=
        List.mem_filter.2 ⟨List.mem_range.2 (jointWL1_colorsG_lt x (n + n) jt), htk⟩
      obtain ⟨_, hv0_lt, hv0_col, _⟩ := ctx.gadget_heads hug1
      have hcnt_v0 := tp.equitable_G (v₁ := i₁)
        (v₂ := ⟨(classVerts n st.colorsG k).headD 0, hv0_lt⟩) hv0_col.symm
      rw [wl1Class_eq_of_colorsG_eq tp.hcol_u0.symm] at hcard1
      rw [hcard1] at hcnt_v0
      have hact := bne_eq_true_iff_toNat_add_eq_one.2 (hcnt_v0.1.symm.trans hcnt_v0.2.symm)
      have heq1 := (twinAffineCandidatePerm_gadget_spec hx ctx ha hug1).2 tp htk_mem hact
      rw [heq_p] at heq1
      have hu1_eq := Bool.xor_left_inj.1 (heq1.symm.trans
        ((twinAffineCandidatePerm_gadget_spec hx ctx ha hug2).2 tp htk_mem (hcol_eq ▸ hact)))
      have hi1_opp := bool_eq_not_of_toNat_add_eq_one hcnt_v0.2.symm
      rw [Graph.induced_adj_vertexEquiv, Graph.induced_adj_vertexEquiv]
      rcases List.mem_cons.1 (tp.hTG ▸ mem_classVerts_iff.2 ⟨jt.isLt, rfl⟩) with hjt0 | hjt1
      · rw [hjt0, hi1_opp, bool_eq_not_of_toNat_add_eq_one
          ((tp.equitable_G (v₁ := i₂) (v₂ := i₁) hcol_eq.symm).1.trans hcnt_v0.2.symm), hu1_eq]
      · rw [List.mem_singleton.1 hjt1, hu1_eq]

private structure IsoData (x : GraphIsomorphismInstance) where
  ψ : x.first.induced ≃g x.second.induced
  hnH : x.second.distinctVertices.length = x.first.distinctVertices.length
  ctx : IsoPerm x
  hψ_apply : ∀ k : Fin x.first.distinctVertices.length,
    ψ (x.first.vertexEquiv k) =
      x.second.vertexEquiv ⟨(ctx.σ₀ k).val, (ctx.σ₀ k).isLt.trans_eq hnH.symm⟩

private noncomputable def IsoData.ofIso {x : GraphIsomorphismInstance}
    (ψ : x.first.induced ≃g x.second.induced) : IsoData x :=
  have hnH : x.second.distinctVertices.length = x.first.distinctVertices.length :=
    length_distinctVertices_eq_of_mem_GraphIsomorphism ⟨ψ⟩
  let σ₀ : Equiv.Perm (Fin x.first.distinctVertices.length) :=
    (x.first.vertexEquiv.trans (ψ.toEquiv.trans x.second.vertexEquiv.symm)).trans (finCongr hnH)
  have hψ_apply (k : Fin x.first.distinctVertices.length) :
      ψ (x.first.vertexEquiv k) =
        x.second.vertexEquiv ⟨(σ₀ k).val, (σ₀ k).isLt.trans_eq hnH.symm⟩ := by
    simp [σ₀]
  ⟨ψ, hnH, ⟨σ₀, fun u v => by
    rw [Bool.eq_iff_iff, ← Graph.induced_adj_vertexEquiv x.first u v,
      ← Graph.induced_adj_vertexEquiv x.second ⟨(σ₀ u).val, (σ₀ u).isLt.trans_eq hnH.symm⟩
        ⟨(σ₀ v).val, (σ₀ v).isLt.trans_eq hnH.symm⟩, ← hψ_apply u, ← hψ_apply v]
    exact ψ.map_adj_iff⟩, hψ_apply⟩

private theorem IsoData.colorsH_eq_iff {x : GraphIsomorphismInstance} (d : IsoData x)
    (j₁ j₂ : Fin x.second.distinctVertices.length) :
    (jointWL1Final x).colorsH.getD j₁.val 0 = (jointWL1Final x).colorsH.getD j₂.val 0 ↔
      x.second.induced.stableColoring (fun _ => ()) (x.second.vertexEquiv j₁) =
        x.second.induced.stableColoring (fun _ => ()) (x.second.vertexEquiv j₂) := by
  have hψ_j (k : Fin x.second.distinctVertices.length) :
      d.ψ (x.first.vertexEquiv (d.ctx.σ₀.symm ⟨k.val, k.isLt.trans_eq d.hnH⟩)) =
        x.second.vertexEquiv k :=
    (d.hψ_apply _).trans (congrArg x.second.vertexEquiv (Fin.ext (by simp)))
  rw [← hψ_j j₁, ← hψ_j j₂, iso_stableColoring_eq_iff d.ψ, ← jointWL1Final_colorsG_eq_iff,
    ← d.ctx.equivariant, ← d.ctx.equivariant,
    congrArg Fin.val (d.ctx.σ₀.apply_symm_apply ⟨j₁.val, j₁.isLt.trans_eq d.hnH⟩),
    congrArg Fin.val (d.ctx.σ₀.apply_symm_apply ⟨j₂.val, j₂.isLt.trans_eq d.hnH⟩)]

private theorem verifyPermIdx_adj_gadget_twin {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (d : IsoData x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a)
    {i j : Fin x.first.distinctVertices.length}
    (hug_i : isGadgetColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD i.val 0) = true)
    (htk_j : isTwinColor x.first x.first.distinctVertices.length
      (jointWL1Final x).colorsG ((jointWL1Final x).colorsG.getD j.val 0) = true) :
    x.second.adjIndex ((twinAffineCandidatePerm x a).getD i.val 0)
        ((twinAffineCandidatePerm x a).getD j.val 0) =
      x.first.adjIndex i.val j.val := by
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  let perm := twinAffineCandidatePerm x a
  let toH : Fin n → Fin H.distinctVertices.length := fun k => ⟨k.val, k.isLt.trans_eq d.hnH.symm⟩
  have hperm_mem_i := twinAffineCandidatePerm_mem_classVerts hx d.ctx ha i
  let v₀ := (classVerts n st.colorsG (st.colorsG.getD i.val 0)).headD 0
  obtain ⟨_, hv0_lt, hv0_col, _⟩ := d.ctx.gadget_heads hug_i
  generalize htk_def : st.colorsG.getD j.val 0 = tk at htk_j
  obtain ⟨tp⟩ := d.ctx.exists_twinPair htk_j
  have hj_mem : j.val = tp.u₀.val ∨ j.val = tp.u₁.val := by
    have hm : j.val ∈ [tp.u₀.val, tp.u₁.val] := tp.hTG ▸ mem_classVerts_iff.2 ⟨j.isLt, htk_def⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
  have hcnt_G := (tp.equitable_G (v₁ := i) (v₂ := ⟨v₀, hv0_lt⟩) hv0_col.symm).1
  have hcnt_H : (H.adjIndex (perm.getD i.val 0) tp.w₀.val).toNat +
        (H.adjIndex (perm.getD i.val 0) tp.w₁.val).toNat =
      (G.adjIndex v₀ tp.u₀.val).toNat + (G.adjIndex v₀ tp.u₁.val).toNat := by
    have hTH' : classVerts H.distinctVertices.length st.colorsH tk =
        [(toH tp.w₀).val, (toH tp.w₁).val] := by
      dsimp only [toH]
      rw [d.hnH]
      exact tp.hTH
    have heq := (twinPair_equitable H d.colorsH_eq_iff (a := toH tp.w₀) (b := toH tp.w₁)
      (v₁ := toH ⟨perm.getD i.val 0, (mem_classVerts_iff.1 hperm_mem_i).1⟩)
      (v₂ := toH (d.ctx.σ₀ ⟨v₀, hv0_lt⟩))
      (fun h => tp.hne_w (Fin.ext (congrArg (Fin.val : Fin H.distinctVertices.length → ℕ) h)))
      hTH' ((mem_classVerts_iff.1 hperm_mem_i).2.trans
        (hv0_col.symm.trans (d.ctx.equivariant ⟨v₀, hv0_lt⟩).symm))).1
    rw [show (toH ⟨perm.getD i.val 0, (mem_classVerts_iff.1 hperm_mem_i).1⟩).val =
        perm.getD i.val 0 from rfl] at heq
    rw [heq]
    rcases tp.hor with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
    · rw [← hs0, ← hs1, d.ctx.hσ₀, d.ctx.hσ₀]
    · rw [← hs0, ← hs1, d.ctx.hσ₀, d.ctx.hσ₀, Nat.add_comm]
  have hperm_j := twinAffineCandidatePerm_getD_of_twin tp a htk_def htk_j
  by_cases hact : (G.adjIndex v₀ tp.u₀.val != G.adjIndex v₀ tp.u₁.val) = true
  · have htk_mem : tk ∈ twinColors G n st.colorsG :=
      List.mem_filter.2 ⟨List.mem_range.2 (htk_def ▸ jointWL1_colorsG_lt x (n + n) j), htk_j⟩
    have hz_w1 := (twinAffineCandidatePerm_gadget_spec hx d.ctx ha hug_i).2 tp htk_mem hact
    rw [bne_eq_true_iff_toNat_add_eq_one.1 hact] at hcnt_G hcnt_H
    have hi_opp := bool_eq_not_of_toNat_add_eq_one hcnt_G
    have hpi_opp := bool_eq_not_of_toNat_add_eq_one hcnt_H
    have hif (b : Bool) : H.adjIndex (perm.getD i.val 0) (if b then tp.w₁.val else tp.w₀.val) =
        if b then H.adjIndex (perm.getD i.val 0) tp.w₁.val
        else !H.adjIndex (perm.getD i.val 0) tp.w₁.val := Bool.casesOn b hpi_opp rfl
    rw [hperm_j, hif, hz_w1]
    rcases hj_mem with hj0 | hj1
    · rw [hj0, decide_eq_true rfl, hi_opp]
      cases a.getD tp.u₀.val false <;> cases G.adjIndex i.val tp.u₁.val <;> rfl
    · rw [hj1, decide_eq_false (Fin.val_ne_of_ne tp.hne_u.symm)]
      cases a.getD tp.u₀.val false <;> cases G.adjIndex i.val tp.u₁.val <;> rfl
  · have hv0_same : G.adjIndex v₀ tp.u₀.val = G.adjIndex v₀ tp.u₁.val := by
      revert hact
      cases G.adjIndex v₀ tp.u₀.val <;> cases G.adjIndex v₀ tp.u₁.val <;> decide
    rw [← hv0_same] at hcnt_G hcnt_H
    have hi_eq := bool_eq_of_toNat_add_eq hcnt_G
    have hpi_eq := bool_eq_of_toNat_add_eq hcnt_H
    have hif (b : Bool) : H.adjIndex (perm.getD i.val 0) (if b then tp.w₁.val else tp.w₀.val) =
        G.adjIndex v₀ tp.u₀.val := Bool.casesOn b hpi_eq.1 hpi_eq.2
    rw [hperm_j, hif]
    rcases hj_mem with hj0 | hj1
    · rw [hj0, hi_eq.1]
    · rw [hj1, hi_eq.2]

private theorem verifyPermIdx_adj_singleton {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (d : IsoData x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a)
    {u v : Fin x.first.distinctVertices.length}
    (h1 : (classVerts x.first.distinctVertices.length (jointWL1Final x).colorsG
      ((jointWL1Final x).colorsG.getD u.val 0)).length = 1) :
    x.second.adjIndex ((twinAffineCandidatePerm x a).getD u.val 0)
        ((twinAffineCandidatePerm x a).getD v.val 0) =
      x.first.adjIndex u.val v.val := by
  have hm := twinAffineCandidatePerm_mem_classVerts hx d.ctx ha
  let pH (k : Fin x.first.distinctVertices.length) : Fin x.second.distinctVertices.length :=
    ⟨(twinAffineCandidatePerm x a).getD k.val 0,
      (mem_classVerts_iff.1 (hm k)).1.trans_eq d.hnH.symm⟩
  let sH (k : Fin x.first.distinctVertices.length) : Fin x.second.distinctVertices.length :=
    ⟨(d.ctx.σ₀ k).val, (d.ctx.σ₀ k).isLt.trans_eq d.hnH.symm⟩
  have hpu : (twinAffineCandidatePerm x a).getD u.val 0 = (d.ctx.σ₀ u).val :=
    list_eq_of_mem_length_one ((d.ctx.colorsH_length _).trans h1) (hm u)
      ((d.ctx.colorsH_mem_iff _ _).2 ⟨u, rfl, mem_classVerts_iff.2 ⟨u.isLt, rfl⟩⟩)
  have hcard1 : (wl1Class x.second.induced (x.second.vertexEquiv (sH u))).card = 1 := by
    rw [← d.hψ_apply u, wl1Class_map_iso d.ψ, Finset.card_map, ← (classVerts_bij_wl1Class u).2.2,
      h1]
  rw [hpu, ← d.ctx.hσ₀ u v, Bool.eq_iff_iff,
    ← Graph.induced_adj_vertexEquiv x.second (sH u) (pH v),
    ← Graph.induced_adj_vertexEquiv x.second (sH u) (sH v)]
  exact adj_iff_of_stableColoring_eq_of_card_wl1Class_eq_one hcard1
    ((d.colorsH_eq_iff (pH v) (sH v)).1
      ((mem_classVerts_iff.1 (hm v)).2.trans (d.ctx.equivariant v).symm))

private theorem verifyPermIdx_adj_pair {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (d : IsoData x)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a)
    (i j : Fin x.first.distinctVertices.length) :
    x.second.adjIndex ((twinAffineCandidatePerm x a).getD i.val 0)
        ((twinAffineCandidatePerm x a).getD j.val 0) =
      x.first.adjIndex i.val j.val := by
  let G := x.first
  let H := x.second
  let n := G.distinctVertices.length
  let st := jointWL1Final x
  have hperm_mem_CH := twinAffineCandidatePerm_mem_classVerts hx d.ctx ha
  have hperm_colH (k : Fin n) :
      st.colorsH.getD ((twinAffineCandidatePerm x a).getD k.val 0) 0 = st.colorsG.getD k.val 0 :=
    (mem_classVerts_iff.1 (hperm_mem_CH k)).2
  let pH : Fin n → Fin H.distinctVertices.length := fun k =>
    ⟨(twinAffineCandidatePerm x a).getD k.val 0,
      (mem_classVerts_iff.1 (hperm_mem_CH k)).1.trans_eq d.hnH.symm⟩
  have hH_resolved := isTwinAffineResolved_of_iso d.ψ hx
  have hcolH_perm_ψ (k : Fin n) :
      H.induced.stableColoring (fun _ => ()) (H.vertexEquiv (pH k)) =
        H.induced.stableColoring (fun _ => ()) (d.ψ (G.vertexEquiv k)) :=
    (d.hψ_apply k).symm ▸ (d.colorsH_eq_iff (pH k) ⟨(d.ctx.σ₀ k).val,
      (d.ctx.σ₀ k).isLt.trans_eq d.hnH.symm⟩).1
      ((hperm_colH k).trans (d.ctx.equivariant k).symm)
  by_cases hs_i : (classVerts n st.colorsG (st.colorsG.getD i.val 0)).length = 1
  · exact verifyPermIdx_adj_singleton hx d ha hs_i
  · by_cases hs_j : (classVerts n st.colorsG (st.colorsG.getD j.val 0)).length = 1
    · rw [adjIndex_comm H, adjIndex_comm G]
      exact verifyPermIdx_adj_singleton hx d ha hs_j
    · by_cases ht_i : isTwinColor G n st.colorsG (st.colorsG.getD i.val 0) = true
      · by_cases ht_j : isTwinColor G n st.colorsG (st.colorsG.getD j.val 0) = true
        · by_cases hsame : st.colorsG.getD i.val 0 = st.colorsG.getD j.val 0
          · by_cases hij : i = j
            · rw [hij, adjIndex_self, adjIndex_self]
            · obtain ⟨tp⟩ := d.ctx.exists_twinPair ht_i
              rw [adjIndex_eq_true_of_pair_mem G tp.hadjG
                    (tp.hTG ▸ mem_classVerts_iff.2 ⟨i.isLt, rfl⟩)
                    (tp.hTG ▸ mem_classVerts_iff.2 ⟨j.isLt, hsame.symm⟩) (Fin.val_ne_of_ne hij),
                  adjIndex_eq_true_of_pair_mem H tp.hadjH (tp.hTH ▸ hperm_mem_CH i)
                    (tp.hTH ▸ hsame ▸ hperm_mem_CH j)
                    (fun h => hij (twinAffineCandidatePerm_injective hx d.ctx ha h))]
          · rw [adjIndex_eq_false_of_not_adj G (a := i) (b := j) fun hadj =>
                  hsame ((jointWL1Final_colorsG_eq_iff x i j).2 (hx.twin_adj_same_class _ _
                    ((isTwinColor_iff x i).1 ht_i) ((isTwinColor_iff x j).1 ht_j) hadj)),
                adjIndex_eq_false_of_not_adj H (a := pH i) (b := pH j) fun hadj => hsame (by
                  have hcH := (d.colorsH_eq_iff (pH i) (pH j)).2
                    (hH_resolved.twin_adj_same_class _ _
                    ((isWL1Twin_of_stableColoring_eq (hcolH_perm_ψ i)).2
                      ((isWL1Twin_map_iff d.ψ _).2 ((isTwinColor_iff x i).1 ht_i)))
                    ((isWL1Twin_of_stableColoring_eq (hcolH_perm_ψ j)).2
                      ((isWL1Twin_map_iff d.ψ _).2 ((isTwinColor_iff x j).1 ht_j))) hadj)
                  rwa [hperm_colH i, hperm_colH j] at hcH)]
        · rw [adjIndex_comm H, adjIndex_comm G]
          exact verifyPermIdx_adj_gadget_twin hx d ha
            (isGadgetColor_of_len_ne_one_of_not_twin G j.isLt hs_j ht_j) ht_i
      · have hug_i := isGadgetColor_of_len_ne_one_of_not_twin G i.isLt hs_i ht_i
        by_cases ht_j : isTwinColor G n st.colorsG (st.colorsG.getD j.val 0) = true
        · exact verifyPermIdx_adj_gadget_twin hx d ha hug_i ht_j
        · have hug_j := isGadgetColor_of_len_ne_one_of_not_twin G j.isLt hs_j ht_j
          rw [adjIndex_eq_false_of_not_adj G (a := i) (b := j)
                (hx.gadget_indep _ _ ((isGadgetColor_iff x i).1 hug_i)
                  ((isGadgetColor_iff x j).1 hug_j)),
              adjIndex_eq_false_of_not_adj H (a := pH i) (b := pH j)
                (hH_resolved.gadget_indep _ _
                  ((isWL1Gadget_of_stableColoring_eq (hcolH_perm_ψ i)).2
                    ((isWL1Gadget_map_iff d.ψ _).2 ((isGadgetColor_iff x i).1 hug_i)))
                  ((isWL1Gadget_of_stableColoring_eq (hcolH_perm_ψ j)).2
                    ((isWL1Gadget_map_iff d.ψ _).2 ((isGadgetColor_iff x j).1 hug_j))))]

/-- On a twin-affine resolved isomorphic pair, *every* assignment `a` satisfying
`(twinAffineSystem x).rows` decodes via `twinAffineCandidatePerm` to a verified
adjacency-preserving bijection. -/
theorem verifyPermIdx_twinAffineCandidatePerm {x : GraphIsomorphismInstance}
    (hx : TwinAffineResolvedGI x) (hiso : x ∈ GraphIsomorphism)
    {a : List Bool} (ha : Holds (twinAffineSystem x).rows a) :
    verifyPermIdx x.first x.second (twinAffineCandidatePerm x a) = true := by
  obtain ⟨ψ⟩ := hiso
  let d := IsoData.ofIso ψ
  have hperm_lt (i : Fin x.first.distinctVertices.length) :
      (twinAffineCandidatePerm x a).getD i.val 0 < x.first.distinctVertices.length :=
    (mem_classVerts_iff.1 (twinAffineCandidatePerm_mem_classVerts hx d.ctx ha i)).1
  have hperm_inj := twinAffineCandidatePerm_injective hx d.ctx ha
  have hperm_len : (twinAffineCandidatePerm x a).length = x.first.distinctVertices.length := by
    simp [twinAffineCandidatePerm]
  simp only [verifyPermIdx, d.hnH, hperm_len, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨trivial, trivial⟩, fun i hi => ⟨hperm_lt ⟨i, hi⟩, fun j hj =>
    if hij : i = j then Or.inl hij
    else Or.inr fun heq => hij (congrArg Fin.val (hperm_inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))⟩⟩,
    fun i hi j hj => verifyPermIdx_adj_pair hx d ha ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- **Exact completeness on `TwinAffineResolvedGI`:** whenever `x` is twin-affine resolved,
`twinAffineGIDecide x = true` iff `x ∈ GraphIsomorphism`. -/
theorem twinAffineGIDecide_eq_true_iff_of_twinAffineResolved
    {x : GraphIsomorphismInstance} (hx : TwinAffineResolvedGI x) :
    twinAffineGIDecide x = true ↔ x ∈ GraphIsomorphism := by
  refine ⟨twinAffineGIDecide_sound, fun hiso => ?_⟩
  have hsat := satisfiable_twinAffineSystem hiso
  rw [twinAffineGIDecide, Bool.and_eq_true]
  exact ⟨(XORSAT.Dense.decide_eq_true_iff _).2 ⟨width_twinAffineSystem x, hsat⟩,
    verifyPermIdx_twinAffineCandidatePerm hx hiso
      (solveBits_spec (width_twinAffineSystem x) hsat).2⟩

/-! ### Graph encoding, multipede completeness, and color-uniform attachment core reduction -/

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
    have hmem_edge (a b : ℕ) (ha : a < n) (hb : b < n) :
        (a, b) ∈ (encodeSimpleGraph e G).edges ↔ G.Adj (e ⟨a, ha⟩) (e ⟨b, hb⟩) := by
      simp only [encodeSimpleGraph, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, Prod.mk.injEq]
      refine ⟨fun ⟨i, _, j, ⟨_, hcond⟩, hia, hjb⟩ => ?_,
        fun hadj => ⟨a, ha, b, ⟨hb, by simp [ha, hb, hadj]⟩, rfl, rfl⟩⟩
      subst hia
      subst hjb
      simpa only [ha, hb, ↓reduceDIte, decide_eq_true_eq] using hcond
    rw [hmem_edge u.val w.val hu hw, hmem_edge w.val u.val hw hu]
    refine ⟨fun hadj => ⟨fun h => G.loopless.irrefl _
          (by rwa [show (⟨u.val, hu⟩ : Fin n) = ⟨w.val, hw⟩ from Fin.ext h] at hadj),
        Or.inl hadj⟩,
      fun ⟨_, h⟩ => h.elim id (fun h' => h'.symm)⟩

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

/-- Original reduction for color-uniform exceptional attachments. Suppose deleting `S` leaves a
twin-affine resolved core `G.induce Sᶜ` and each vertex of `T` has constant adjacency on every
round-`r` color class of `H.induce Tᶜ`. Then existence of an isomorphism `G ≃g H` mapping `S`
bijectively onto `T` reduces to one call to `twinAffineGIDecide` on the encoded cores together with
an induced isomorphism `G.induce S ≃g H.induce T` matching cross-edges by round-`r` refinement
color. When `S` and `T` are isomorphism-invariant (`∀ ψ : G ≃g H, Set.BijOn ψ S T`), the left-hand
side is equivalent to `Nonempty (G ≃g H)`. -/
theorem exists_iso_bijOn_iff_twinAffineCore {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set V) (T : Set W)
    [Fintype (Sᶜ : Set V)] [DecidableEq (Sᶜ : Set V)]
    [DecidableRel (G.induce Sᶜ).Adj] [DecidableRel (H.induce Tᶜ).Adj]
    [(H.induce Tᶜ).LocallyFinite]
    {m n : ℕ} (e : Fin m ≃ (Sᶜ : Set V)) (f : Fin n ≃ (Tᶜ : Set W)) (r : ℕ)
    (hres : IsTwinAffineResolved (G.induce Sᶜ))
    (hflat : ∀ (j : T) (v w : (Tᶜ : Set W)),
      (H.induce Tᶜ).refinementColoring (fun _ => ()) r v =
        (H.induce Tᶜ).refinementColoring (fun _ => ()) r w →
      (H.Adj j v ↔ H.Adj j w)) :
    (∃ ψ : G ≃g H, Set.BijOn ψ S T) ↔
      twinAffineGIDecide ⟨encodeSimpleGraph e (G.induce Sᶜ),
        encodeSimpleGraph f (H.induce Tᶜ)⟩ = true ∧
      ∃ τ : G.induce S ≃g H.induce T,
        ∀ (i : S) (v : (Sᶜ : Set V)) (w : (Tᶜ : Set W)),
          (H.induce Tᶜ).refinementColoring (fun _ => ()) r w =
            (G.induce Sᶜ).refinementColoring (fun _ => ()) r v →
          (H.Adj (τ i) w ↔ G.Adj i v) := by
  classical
  let a := encodeSimpleGraphInducedIso e (G.induce Sᶜ)
  let b := encodeSimpleGraphInducedIso f (H.induce Tᶜ)
  have hx : TwinAffineResolvedGI ⟨encodeSimpleGraph e (G.induce Sᶜ),
      encodeSimpleGraph f (H.induce Tᶜ)⟩ := isTwinAffineResolved_of_iso a.symm hres
  rw [twinAffineGIDecide_eq_true_iff_of_twinAffineResolved hx]
  constructor
  · rintro ⟨ψ, hψ⟩
    let core : G.induce Sᶜ ≃g H.induce Tᶜ := ψ.induce (hψ.compl ψ.toEquiv.bijective)
    let τ : G.induce S ≃g H.induce T := ψ.induce hψ
    refine ⟨⟨a.trans (core.trans b.symm)⟩, τ, fun i v w hw => ?_⟩
    have hc := core.refinementColoring_apply (ψ₀ := fun _ => ()) (fun _ => rfl) r v
    exact (hflat (τ i) w (core v) (hw.trans hc.symm)).trans ψ.map_adj_iff
  · rintro ⟨⟨φ⟩, τ, hcross⟩
    let core : G.induce Sᶜ ≃g H.induce Tᶜ := a.symm.trans (φ.trans b)
    have hmix (i : S) (v : (Sᶜ : Set V)) : H.Adj (τ i) (core v) ↔ G.Adj i v :=
      hcross i v (core v) (core.refinementColoring_apply (ψ₀ := fun _ => ()) (fun _ => rfl) r v)
    let σ := (Equiv.Set.sumCompl S).symm.trans
      ((Equiv.sumCongr τ.toEquiv core.toEquiv).trans (Equiv.Set.sumCompl T))
    have hσS (i : S) : σ i = τ i := by simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem i.property]
    refine ⟨⟨σ, fun {u v} => ?_⟩, fun x hx => ?_, σ.injective.injOn, fun y hy => ?_⟩
    · obtain ⟨i, rfl⟩ := (Equiv.Set.sumCompl S).surjective u
      obtain ⟨j, rfl⟩ := (Equiv.Set.sumCompl S).surjective v
      simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
      rcases i with i | i <;> rcases j with j | j
      · exact τ.map_adj_iff
      · exact hmix i j
      · exact (H.adj_comm _ _).trans ((hmix j i).trans (G.adj_comm _ _))
      · exact core.map_adj_iff
    · change σ x ∈ T
      rw [hσS ⟨x, hx⟩]
      exact (τ ⟨x, hx⟩).property
    · refine ⟨(τ.symm ⟨y, hy⟩ : V), (τ.symm ⟨y, hy⟩).property, ?_⟩
      change σ (τ.symm ⟨y, hy⟩) = y
      simp [hσS]

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
