/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.PoolSymmetry
import CslibFrontier.Probability.PMF.Symmetry
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Fintype

/-!
# Section 8.1 Observation/Target Fiber Bound

Stabilizer-orbit bound (`fiber_le_queryFreePoolDist`) upper-bounding the conditional probability
mass of any `(obs8, target8)` fiber under the query-free pool distribution `innerPoolDist` using the
equivariance action from `LowerBound.PoolSymmetry`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CellProbe.obs8`: observable tuple `(a, B, d)`.
* `Cslib.DataStructure.Dictionary.CellProbe.target8`: secret target `(K \ D, v|_{A ∪ B ∪ K})`.

## Main results

* `Cslib.DataStructure.Dictionary.CellProbe.fiber_le_queryFreePoolDist`: point-mass upper bound for
  `target8` conditioned on `obs8`.
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.DataStructure.Dictionary.CellProbe

open Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.Probability

/-! #### Section 8 observation/target fiber bound and 6-piece prefix-free message -/

/-- Public observation `(a, B, d)` in the Section 8.1 communication protocol. -/
@[expose] def obs8 {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) :
    (Fin m → Fin U) × Finset (Fin U) × (Fin m → Fin U) :=
  (fun r => segInsertedKeys sb.1.keys t₀ m ht₀ r,
   sb.2,
   fun r => segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀ r)

private def obsFixedSet {U m : ℕ}
    (o : (Fin m → Fin U) × Finset (Fin U) × (Fin m → Fin U)) : Finset (Fin U) :=
  Finset.univ.image o.1 ∪ o.2.1 ∪ Finset.univ.image o.2.2

/-- Secret target `(K \ D, v|_{A ∪ B ∪ K})` recovered by the Section 8.1 protocol. -/
@[expose] def target8 {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) :
    Finset (Fin U) × (Fin U → Option (Fin V)) :=
  (sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
      Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀),
   fun u => if u ∈ sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) ∪
       sb.1.insertedSet t₀ m ht₀ ∪ sb.2 then some (sb.1.kv u) else none)

open Classical in
theorem fiber_le_queryFreePoolDist {U V n t₀ m g P_size : ℕ}
    (hU : 3 * n ≤ U) (hV : 1 ≤ V) (_hm_n : 2 * m ≤ n) (hg : g < m / 2) {ht₀ : t₀ + m ≤ n}
    (ctx : PoolCtx U V n t₀ m g P_size ht₀)
    (o : (Fin m → Fin U) × Finset (Fin U) × (Fin m → Fin U))
    (T : Finset (Fin U) × (Fin U → Option (Fin V))) :
    let μ_g := innerPoolDist (by omega) hV ctx.Fg ctx.hne
    let M_nat := (U - 3 * m).choose (n - m) * V ^ (n + 2 * m - g)
    ((μ_g.map fun sb => (obs8 t₀ m ht₀ sb, target8 t₀ m ht₀ sb)) (o, T)).toReal ≤
      ((μ_g.map (obs8 t₀ m ht₀)) o).toReal / (M_nat : ℝ) := by
  dsimp only
  let _ : NeZero V := ⟨by omega⟩
  let _ : Nonempty (HardKeyValSeed U V n) := ⟨⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩⟩
  let μ_g := innerPoolDist (by omega : 2 * n ≤ U) hV ctx.Fg ctx.hne
  let M_nat := (U - 3 * m).choose (n - m) * V ^ (n + 2 * m - g)
  have hM_pos : (0 : ℝ) < (M_nat : ℝ) := by
    dsimp only [M_nat]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos hV)
  let S_comp := Finset.univ \ obsFixedSet o
  let G := Equiv.Perm ↥S_comp × (Fin U → Fin V)
  let actG (γ : G) :
      (HardKeyValSeed U V n × Finset (Fin U)) ≃ (HardKeyValSeed U V n × Finset (Fin U)) :=
    (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1) γ.2).prodCongr (Equiv.refl _)
  have hactG (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U)) :
      actG γ sb = (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1) γ.2 sb.1, sb.2) := rfl
  have hfix (π_sub : Equiv.Perm ↥S_comp) {x : Fin U} (hx : x ∈ obsFixedSet o) :
      Equiv.Perm.ofSubtype π_sub x = x :=
    Equiv.Perm.ofSubtype_apply_of_not_mem π_sub (by simp [S_comp, hx])
  have hobs_fwd (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U))
      (ho : obs8 t₀ m ht₀ sb = o) : obs8 t₀ m ht₀ (actG γ sb) = o := by
    rcases sb with ⟨s, B⟩; rcases o with ⟨a_fn, B_set, d_fn⟩
    obtain ⟨ha, hB, hd⟩ := (Prod.mk.inj ho).imp id Prod.mk.inj; subst hB
    rw [hactG]; dsimp only [obs8]
    refine Prod.ext (funext fun r => ?_) (Prod.ext rfl (funext fun r => ?_))
    · simpa only [segInsertedKeys_apply, actSeed8Equiv, Equiv.coe_fn_mk,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding] using
        (hfix γ.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_univ r, congrFun ha.symm r⟩)))).trans (congrFun ha r)
    · simpa only [segDeletedKeys_apply, actSeed8Equiv, Equiv.coe_fn_mk,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding] using
        (hfix γ.1 (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_univ r, congrFun hd.symm r⟩))).trans (congrFun hd r)
  have hobs_iff (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U)) :
      obs8 t₀ m ht₀ (actG γ sb) = o ↔ obs8 t₀ m ht₀ sb = o := by
    refine ⟨fun h => ?_, hobs_fwd γ sb⟩
    have hback := hobs_fwd (γ.1⁻¹, 0) (actG γ sb) h
    rw [hactG, hactG] at hback
    have hkeys : (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1⁻¹) 0
        (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1) γ.2 sb.1)).keys = sb.1.keys :=
      Function.Embedding.ext fun i => by
        change (Equiv.Perm.ofSubtype γ.1⁻¹) ((Equiv.Perm.ofSubtype γ.1) (sb.1.keys i)) = _
        rw [map_inv]; exact (Equiv.Perm.ofSubtype γ.1).symm_apply_apply _
    dsimp only [obs8] at hback ⊢; rw [hkeys] at hback; exact hback
  have hB_fix (π_sub : Equiv.Perm ↥S_comp) {B : Finset (Fin U)} (hBo : B = o.2.1) :
      B.map (Equiv.Perm.ofSubtype π_sub).toEmbedding = B := by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, ?_⟩⟩
    · rwa [← hyx, hfix π_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hBo ▸ hy)))]
    · exact hfix π_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hBo ▸ hx)))
  have hμ_obs (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U))
      (ho : obs8 t₀ m ht₀ sb = o) : (μ_g (actG γ sb)).toReal = (μ_g sb).toReal := by
    rcases sb with ⟨s, B⟩
    have hBo : B = o.2.1 := (Prod.mk.inj (Prod.mk.inj ho).2).1
    change (μ_g (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1) γ.2 s, B)).toReal = (μ_g (s, B)).toReal
    conv_lhs => rw [← hB_fix γ.1 hBo]
    exact toReal_innerPoolDist_actSeed8Equiv (by omega : 2 * n ≤ U) hV ctx _ γ.2 s B
  refine PMF.toReal_map_pair_le_div_of_orbit_bound μ_g (obs8 t₀ m ht₀) (target8 t₀ m ht₀) o T actG
    hM_pos (fun γ sb ho => hμ_obs γ sb ((hobs_iff γ sb).mp ho)) fun sb hsupp => ?_
  by_cases ho : obs8 t₀ m ht₀ sb = o
  · have hB_Fg : sb.2 ∈ ctx.Fg sb.1 := of_not_not fun h =>
      (ENNReal.toReal_pos ((_root_.PMF.mem_support_iff μ_g sb).mp hsupp)
        (PMF.apply_ne_top μ_g sb)).ne' (by dsimp only [μ_g]; rw [toReal_innerPoolDist_apply,
          ite_eq_right h])
    rw [Finset.filter_congr fun γ _ => and_congr_left' (hobs_iff γ sb),
      Finset.filter_congr fun γ _ => hobs_iff γ sb]
    simp only [ho, true_and, Finset.filter_true, Finset.card_univ]
    rcases sb with ⟨s, B⟩; rcases T with ⟨K_rem, kv_opt⟩
    dsimp only at hB_Fg
    obtain ⟨hB_pow, hAB_card⟩ := Finset.mem_filter.mp (ctx.hFg s ▸ hB_Fg)
    obtain ⟨hB_pool, hB_card⟩ := Finset.mem_powersetCard.mp hB_pow
    let ht₀_n : t₀ ≤ n := Nat.le_of_add_right_le ht₀
    let K₀ := s.activeKeys t₀ ht₀_n \ Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
    have hK₀_card : K₀.card = n - m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (segDeletedKeys_subset_activeKeys s ht₀),
        card_activeKeys s ht₀_n, card_deletedSet s ht₀]
    have hK₀_sub : K₀ ⊆ S_comp := fun u hu => by
      obtain ⟨huK, huD⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu_fix => ?_⟩
      obtain ⟨ha, hBo, hd⟩ := (Prod.mk.inj ho.symm).imp id Prod.mk.inj
      rcases Finset.mem_union.mp hu_fix with huAB | huD'
      · rcases Finset.mem_union.mp huAB with huA | huB
        · rw [ha] at huA; exact Finset.disjoint_left.mp (ctx.hdisj s) (ctx.hA s huA) huK
        · rw [hBo] at huB; exact Finset.disjoint_left.mp (ctx.hdisj s) (hB_pool huB) huK
      · rw [hd] at huD'; exact huD huD'
    have hS_comp_ge : U - 3 * m ≤ S_comp.card := by
      have h1 := (Finset.card_image_le (s := Finset.univ) (f := o.1)).trans_eq (Finset.card_fin m)
      have h3 := (Finset.card_image_le (s := Finset.univ) (f := o.2.2)).trans_eq (Finset.card_fin m)
      have ho_card : o.2.1.card = m := (Prod.mk.inj (Prod.mk.inj ho).2).1 ▸ hB_card
      have ho_le : (obsFixedSet o).card ≤ 3 * m := (Finset.card_union_le _ _).trans
        (by have := Finset.card_union_le (Finset.univ.image o.1) o.2.1; omega)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    let stab (K' : Finset (Fin U)) := Finset.univ.filter fun π_sub : Equiv.Perm ↥S_comp =>
      K₀.map (Equiv.Perm.ofSubtype π_sub).toEmbedding = K'
    have hstab_le : (stab K_rem).card * (U - 3 * m).choose (n - m) ≤
        Fintype.card (Equiv.Perm ↥S_comp) := by
      by_cases hKr : K_rem ∈ S_comp.powersetCard (n - m)
      · have hstab_eq (K' : Finset (Fin U)) (hK' : K' ∈ S_comp.powersetCard (n - m)) :
            (stab K_rem).card = (stab K').card := by
          let subSet (A : Finset (Fin U)) : Finset ↥S_comp := A.subtype (· ∈ S_comp)
          have hsub_map (A : Finset (Fin U)) (hA : A ∈ S_comp.powersetCard (n - m)) :
              (subSet A).map (Function.Embedding.subtype _) = A :=
            Finset.subtype_map_of_mem fun _ hx => (Finset.mem_powersetCard.mp hA).1 hx
          have hsub_card (A : Finset (Fin U)) (hA : A ∈ S_comp.powersetCard (n - m)) :
              (subSet A).card = n - m := by
            rw [← Finset.card_map, hsub_map A hA, (Finset.mem_powersetCard.mp hA).2]
          obtain ⟨σ_sub, hσ_sub_map⟩ := Equiv.Perm.exists_map_finset_eq
            (subSet K_rem) (subSet K') ((hsub_card K_rem hKr).trans (hsub_card K' hK').symm)
          have hσ_map : K_rem.map (Equiv.Perm.ofSubtype σ_sub).toEmbedding = K' := by
            rw [← hsub_map K_rem hKr, ← hsub_map K' hK', ← hσ_sub_map, Finset.map_map,
              Finset.map_map]
            congr 1; ext x : 1; exact Equiv.Perm.ofSubtype_apply_coe σ_sub x
          refine Finset.card_equiv (Equiv.mulLeft σ_sub) fun π_sub => ?_
          simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
          rw [map_mul Equiv.Perm.ofSubtype,
            show (Equiv.Perm.ofSubtype σ_sub * Equiv.Perm.ofSubtype π_sub).toEmbedding =
              (Equiv.Perm.ofSubtype π_sub).toEmbedding.trans
                (Equiv.Perm.ofSubtype σ_sub).toEmbedding from rfl,
            ← Finset.map_map, ← hσ_map]
          exact Finset.map_inj.symm
        have hdisj : ((S_comp.powersetCard (n - m) : Set (Finset (Fin U)))).PairwiseDisjoint
            stab := fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun π_sub h₁ h₂ =>
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
        calc (stab K_rem).card * (U - 3 * m).choose (n - m)
            ≤ (stab K_rem).card * (S_comp.powersetCard (n - m)).card := by
              rw [Finset.card_powersetCard]
              exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hS_comp_ge)
          _ = ∑ K' ∈ S_comp.powersetCard (n - m), (stab K').card := by
              rw [Finset.sum_congr rfl fun K' hK' => (hstab_eq K' hK').symm,
                Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ Fintype.card (Equiv.Perm ↥S_comp) := by
              rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_univ _
      · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun π_sub hπ => hKr <| by
          rw [← (Finset.mem_filter.mp hπ).2, Finset.mem_powersetCard, Finset.card_map]
          refine ⟨fun y hy => ?_, hK₀_card⟩
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
          have hxS := hK₀_sub hx
          simpa only [Equiv.coe_toEmbedding, Equiv.Perm.ofSubtype_apply_of_mem π_sub hxS] using
            (π_sub ⟨x, hxS⟩).property), zero_mul]
        exact Nat.zero_le _
    -- Value-shift bound for each fixed π_sub
    have hval_le (π_sub : Equiv.Perm ↥S_comp) :
        ((Finset.univ.filter fun δ : Fin U → Fin V =>
            (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt).card) *
          V ^ (n + 2 * m - g) ≤ Fintype.card (Fin U → Fin V) := by
      let τ := Equiv.Perm.ofSubtype π_sub
      let U_cov := (s.activeKeys t₀ ht₀_n).map τ.toEmbedding ∪
        (s.insertedSet t₀ m ht₀).map τ.toEmbedding ∪ B
      have hU_cov_card : U_cov.card = n + 2 * m - g := by
        have hmap_all : U_cov =
            (s.activeKeys t₀ ht₀_n ∪ (s.insertedSet t₀ m ht₀ ∪ B)).map τ.toEmbedding := by
          dsimp only [U_cov]
          rw [Finset.union_assoc, Finset.map_union, Finset.map_union,
            hB_fix π_sub (Prod.mk.inj (Prod.mk.inj ho).2).1]
        have hAB_u : (s.insertedSet t₀ m ht₀ ∪ B).card = 2 * m - g := by
          have hu := Finset.card_union_add_card_inter (s.insertedSet t₀ m ht₀) B
          rw [card_insertedSet s ht₀, hB_card, hAB_card] at hu; omega
        have hdisj_KAB : Disjoint (s.activeKeys t₀ ht₀_n) (s.insertedSet t₀ m ht₀ ∪ B) :=
          Finset.disjoint_union_right.mpr
            ⟨((ctx.hdisj s).mono_left (ctx.hA s)).symm, ((ctx.hdisj s).mono_left hB_pool).symm⟩
        rw [hmap_all, Finset.card_map, Finset.card_union_of_disjoint hdisj_KAB, hAB_u,
          card_activeKeys s ht₀_n]; omega
      let F_δ := Finset.univ.filter fun δ : Fin U → Fin V =>
        (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt
      have hinj : Set.InjOn (fun (δ : Fin U → Fin V) (u : ↥(Finset.univ \ U_cov)) => δ u.val)
          (F_δ : Set (Fin U → Fin V)) := fun δ₁ h₁ δ₂ h₂ hrest => funext fun u => by
        by_cases hu : u ∈ U_cov
        · have heval (δ : Fin U → Fin V) (hδ : δ ∈ F_δ) :
              some (s.kv (τ.symm u) + δ u) = kv_opt u := by
            have heq := congrFun (Finset.mem_filter.mp hδ).2 u
            rw [hactG] at heq
            dsimp only [target8] at heq
            rw [actSeed8Equiv_activeKeys, actSeed8Equiv_insertedSet] at heq
            dsimp only [U_cov, τ] at hu
            simpa only [hu, ↓reduceIte, actSeed8Equiv, Equiv.coe_fn_mk] using heq
          exact add_left_cancel (Option.some.inj ((heval δ₁ h₁).trans (heval δ₂ h₂).symm))
        · exact congrFun hrest ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
      have hcard_Fδ : F_δ.card ≤ V ^ (U - (n + 2 * m - g)) := by
        refine (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj).trans_eq ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hU_cov_card]
      calc F_δ.card * V ^ (n + 2 * m - g)
          ≤ V ^ (U - (n + 2 * m - g)) * V ^ (n + 2 * m - g) := Nat.mul_le_mul_right _ hcard_Fδ
        _ = V ^ U := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = Fintype.card (Fin U → Fin V) := by simp only [Fintype.card_fun, Fintype.card_fin]
    have hsplit_sum : (Finset.univ.filter fun γ : G =>
          target8 t₀ m ht₀ (actG γ (s, B)) = (K_rem, kv_opt)).card =
        ∑ π_sub ∈ stab K_rem,
          (Finset.univ.filter fun δ : Fin U → Fin V =>
            (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt).card := by
      have hfst (π_sub : Equiv.Perm ↥S_comp) (δ : Fin U → Fin V) :
          (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).1 =
            K₀.map (Equiv.Perm.ofSubtype π_sub).toEmbedding := by
        rw [hactG]; dsimp only [target8, K₀]
        rw [actSeed8Equiv_activeKeys, actSeed8Equiv_deletedSet, Finset.map_sdiff]
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π_sub _ => ?_
      simp only [Prod.ext_iff, hfst, Finset.card_filter]; split_ifs with h <;> simp [h]
    have hnat_ineq : (Finset.univ.filter fun γ : G =>
          target8 t₀ m ht₀ (actG γ (s, B)) = (K_rem, kv_opt)).card * M_nat ≤ Fintype.card G := by
      dsimp only [M_nat, G]
      rw [Fintype.card_prod, hsplit_sum, mul_comm ((U - 3 * m).choose (n - m)),
        ← mul_assoc, Finset.sum_mul]
      calc (∑ π_sub ∈ stab K_rem,
            (Finset.univ.filter fun δ : Fin U → Fin V =>
              (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt).card *
                V ^ (n + 2 * m - g)) * (U - 3 * m).choose (n - m)
          ≤ (∑ _π_sub ∈ stab K_rem, Fintype.card (Fin U → Fin V)) *
              (U - 3 * m).choose (n - m) :=
            Nat.mul_le_mul_right _ (Finset.sum_le_sum fun π_sub _ => hval_le π_sub)
        _ = ((stab K_rem).card * (U - 3 * m).choose (n - m)) * Fintype.card (Fin U → Fin V) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ Fintype.card (Equiv.Perm ↥S_comp) * Fintype.card (Fin U → Fin V) :=
            Nat.mul_le_mul_right _ hstab_le
    exact_mod_cast hnat_ineq
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun γ _ h =>
        ho ((hobs_iff γ sb).mp h.1)), Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _

end Cslib.DataStructure.Dictionary.CellProbe
