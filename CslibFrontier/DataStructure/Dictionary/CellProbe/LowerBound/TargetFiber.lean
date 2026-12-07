/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.CellProbe.LowerBound.PoolSymmetry
import CslibFrontier.Probability.PMF.Symmetry
import Mathlib.GroupTheory.Perm.Support.Finset.Basic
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

private def obsFixedSet {U m : ℕ} (a : Fin m → Fin U) (B : Finset (Fin U))
    (d : Fin m → Fin U) : Finset (Fin U) :=
  Finset.univ.image a ∪ B ∪ Finset.univ.image d

/-- Secret target `(K \ D, v|_{A ∪ B ∪ K})` recovered by the Section 8.1 protocol. -/
@[expose] def target8 {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n)
    (sb : HardKeyValSeed U V n × Finset (Fin U)) :
    Finset (Fin U) × (Fin U → Option (Fin V)) :=
  (sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) \
      Finset.univ.image (segDeletedKeys sb.1.keys sb.1.delPerm t₀ m ht₀),
   fun u => if u ∈ sb.1.activeKeys t₀ (Nat.le_of_add_right_le ht₀) ∪
       sb.1.insertedSet t₀ m ht₀ ∪ sb.2 then some (sb.1.kv u) else none)

/-- Orbit-stabilizer count for `Equiv.Perm β` acting on `Finset β`: at most
`|Sym(β)| / C(|β|, |A|)` permutations send `A` to `B`. -/
private theorem card_perm_map_eq_mul_choose_le {β : Type*} [Fintype β] [DecidableEq β]
    (A B : Finset β) :
    (Finset.univ.filter fun π : Equiv.Perm β => A.map π.toEmbedding = B).card *
      (Fintype.card β).choose A.card ≤ Fintype.card (Equiv.Perm β) := by
  by_cases hcard : B.card = A.card
  · have hpart := PMF.card_mul_card_filter_eq_of_equiv Finset.univ
      (fun π : Equiv.Perm β => A.map π.toEmbedding) (Finset.univ.powersetCard A.card)
      (fun π _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_map _⟩) B
      fun C hC => by
        obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq C B
          ((Finset.mem_powersetCard.mp hC).2.trans hcard.symm)
        refine ⟨Equiv.mulLeft σ, fun _ => by simp only [Finset.mem_univ], fun π => ?_⟩
        rw [Equiv.coe_mulLeft, show (σ * π).toEmbedding = π.toEmbedding.trans σ.toEmbedding
          from rfl, ← Finset.map_map, ← hσ]
        exact Finset.map_inj
    rw [Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, mul_comm] at hpart
    exact hpart.le
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun π _
        (h : A.map π.toEmbedding = B) => hcard (h ▸ Finset.card_map _)), zero_mul]
    exact Nat.zero_le _

/-- Fixing an additive shift `f + δ` on a subset `S` restricts `δ : α → β` to at most
`|β|^(|α| - |S|)` choices. -/
private theorem card_filter_add_restr_eq_mul_pow_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Add β] [IsLeftCancelAdd β] (S : Finset α) (f : α → β)
    (g : α → Option β) :
    (Finset.univ.filter fun δ : α → β =>
      (fun u => if u ∈ S then some (f u + δ u) else none) = g).card *
      (Fintype.card β) ^ S.card ≤ Fintype.card (α → β) := by
  let F := Finset.univ.filter fun δ : α → β =>
    (fun u => if u ∈ S then some (f u + δ u) else none) = g
  have hinj : Set.InjOn (fun (δ : α → β) (u : ↥Sᶜ) => δ u.val) (F : Set _) :=
    fun δ₁ h₁ δ₂ h₂ hrest => funext fun u => by
      by_cases hu : u ∈ S
      · have heq := congrFun ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) u
        simp only [hu, ↓reduceIte, Option.some.injEq] at heq
        exact add_left_cancel heq
      · exact congrFun hrest ⟨u, Finset.mem_compl.mpr hu⟩
  have hcard : F.card ≤ (Fintype.card β) ^ (Fintype.card α - S.card) :=
    (Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj).trans_eq (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_compl])
  exact (Nat.mul_le_mul_right _ hcard).trans_eq (by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S), Fintype.card_fun])

open Classical in
theorem fiber_le_queryFreePoolDist {U V n t₀ m g P_size : ℕ}
    (hU : 3 * n ≤ U) (hV : 1 ≤ V) (_hm_n : 2 * m ≤ n) (_hg : g < m / 2) {ht₀ : t₀ + m ≤ n}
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
  have hM_pos : 0 < M_nat := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos hV)
  rcases o with ⟨a_fn, B_set, d_fn⟩
  rcases T with ⟨K_rem, kv_opt⟩
  let S_comp := Finset.univ \ obsFixedSet a_fn B_set d_fn
  let G := Equiv.Perm ↥S_comp × (Fin U → Fin V)
  let actG (γ : G) :
      (HardKeyValSeed U V n × Finset (Fin U)) ≃ (HardKeyValSeed U V n × Finset (Fin U)) :=
    (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1) γ.2).prodCongr (Equiv.refl _)
  have hactG (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U)) :
      actG γ sb = (actSeed8Equiv (Equiv.Perm.ofSubtype γ.1) γ.2 sb.1, sb.2) := rfl
  have hfix (π_sub : Equiv.Perm ↥S_comp) {x : Fin U} (hx : x ∈ obsFixedSet a_fn B_set d_fn) :
      Equiv.Perm.ofSubtype π_sub x = x :=
    Equiv.Perm.ofSubtype_apply_of_not_mem π_sub (Finset.notMem_sdiff_of_mem_right hx)
  have hfix_iff (π_sub : Equiv.Perm ↥S_comp) {x y : Fin U}
      (hx : x ∈ obsFixedSet a_fn B_set d_fn) :
      Equiv.Perm.ofSubtype π_sub y = x ↔ y = x :=
    ⟨fun h => (Equiv.Perm.ofSubtype π_sub).injective (h.trans (hfix π_sub hx).symm),
      fun h => by rw [h, hfix π_sub hx]⟩
  have hobs_iff (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U)) :
      obs8 t₀ m ht₀ (actG γ sb) = (a_fn, B_set, d_fn) ↔ obs8 t₀ m ht₀ sb = (a_fn, B_set, d_fn) := by
    simp only [hactG, obs8, Prod.mk.injEq, funext_iff, segInsertedKeys_apply, segDeletedKeys_apply,
      actSeed8Equiv, Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact and_congr
      (forall_congr' fun r => hfix_iff γ.1 (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))))
      (and_congr Iff.rfl (forall_congr' fun r => hfix_iff γ.1
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))))
  have hB_fix (π_sub : Equiv.Perm ↥S_comp) :
      B_set.map (Equiv.Perm.ofSubtype π_sub).toEmbedding = B_set := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hy, hyx⟩ =>
        (hfix π_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hy))).symm.trans hyx ▸ hy,
      fun hx => ⟨x, hx, hfix π_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hx))⟩⟩
  have hμ_obs (γ : G) (sb : HardKeyValSeed U V n × Finset (Fin U))
      (ho : obs8 t₀ m ht₀ (actG γ sb) = (a_fn, B_set, d_fn)) :
      (μ_g (actG γ sb)).toReal = (μ_g sb).toReal := by
    rcases sb with ⟨s, B⟩
    obtain ⟨_, rfl, _⟩ := (Prod.mk.inj ((hobs_iff γ (s, B)).mp ho)).imp id Prod.mk.inj
    simpa only [hactG, hB_fix γ.1] using
      toReal_innerPoolDist_actSeed8Equiv (by omega : 2 * n ≤ U) hV ctx
        (Equiv.Perm.ofSubtype γ.1) γ.2 s B
  refine PMF.toReal_map_pair_le_div_nat_of_orbit_bound μ_g (obs8 t₀ m ht₀) (target8 t₀ m ht₀)
    (a_fn, B_set, d_fn) (K_rem, kv_opt) actG hM_pos hμ_obs fun ⟨s, B⟩ hsupp ⟨γ₀, hγ₀⟩ => ?_
  have ho : obs8 t₀ m ht₀ (s, B) = (a_fn, B_set, d_fn) := (hobs_iff γ₀ (s, B)).mp hγ₀
  have hB_Fg : B ∈ ctx.Fg s := mem_support_innerPoolDist_iff.mp hsupp
  rw [Finset.filter_congr fun γ _ => and_congr_left' (hobs_iff γ (s, B)),
    Finset.filter_congr fun γ _ => hobs_iff γ (s, B)]
  simp only [ho, true_and, Finset.filter_true, Finset.card_univ]
  obtain ⟨hB_pow, hAB_card⟩ := Finset.mem_filter.mp (ctx.hFg s ▸ hB_Fg)
  obtain ⟨hB_pool, hB_card⟩ := Finset.mem_powersetCard.mp hB_pow
  dsimp only [obs8] at ho
  obtain ⟨ha_eq, rfl, hd_eq⟩ := (Prod.mk.inj ho).imp id Prod.mk.inj
  let ht₀_n : t₀ ≤ n := Nat.le_of_add_right_le ht₀
  let K₀ := s.activeKeys t₀ ht₀_n \ Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
  have hK₀_card : K₀.card = n - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (segDeletedKeys_subset_activeKeys s ht₀),
      card_activeKeys s ht₀_n, card_deletedSet s ht₀]
  have hK₀_sub : K₀ ⊆ S_comp := fun u hu =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu_fix => by
      obtain ⟨huK, huD⟩ := Finset.mem_sdiff.mp hu
      simp only [obsFixedSet, Finset.mem_union, ← ha_eq, ← hd_eq] at hu_fix
      rcases hu_fix with (huA | huB) | huD'
      · exact Finset.disjoint_left.mp (ctx.hdisj s) (ctx.hA s huA) huK
      · exact Finset.disjoint_left.mp (ctx.hdisj s) (hB_pool huB) huK
      · exact huD huD'⟩
  have hS_comp_ge : U - 3 * m ≤ S_comp.card := by
    have hfix_le : (obsFixedSet a_fn B d_fn).card ≤ 3 * m := by
      have h := (Finset.card_union_le (Finset.univ.image a_fn ∪ B) (Finset.univ.image d_fn)).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_fin m)) hB_card.le))
          (Finset.card_image_le.trans_eq (Finset.card_fin m)))
      exact h.trans_eq (by omega)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.sub_le_sub_left hfix_le U
  let stab := Finset.univ.filter fun π_sub : Equiv.Perm ↥S_comp =>
    K₀.map (Equiv.Perm.ofSubtype π_sub).toEmbedding = K_rem
  have hstab_le : stab.card * (U - 3 * m).choose (n - m) ≤ Fintype.card (Equiv.Perm ↥S_comp) := by
    by_cases hKr : K_rem ⊆ S_comp
    · let sub (A : Finset (Fin U)) : Finset ↥S_comp := A.subtype (· ∈ S_comp)
      have hsub_map (A : Finset (Fin U)) (hA : A ⊆ S_comp) :
          (sub A).map (Function.Embedding.subtype _) = A :=
        Finset.subtype_map_of_mem fun _ hx => hA hx
      have hstab_eq : stab = Finset.univ.filter fun π_sub : Equiv.Perm ↥S_comp =>
          (sub K₀).map π_sub.toEmbedding = sub K_rem := Finset.filter_congr fun π_sub _ => by
        conv_lhs => rw [← hsub_map K₀ hK₀_sub, ← hsub_map K_rem hKr, Finset.map_map]
        have heq : (Function.Embedding.subtype _).trans (Equiv.Perm.ofSubtype π_sub).toEmbedding =
            π_sub.toEmbedding.trans (Function.Embedding.subtype _) :=
          Function.Embedding.ext fun x => Equiv.Perm.ofSubtype_apply_coe π_sub x
        rw [heq, ← Finset.map_map]
        exact Finset.map_inj
      have hsub_card : (sub K₀).card = n - m := by
        rw [← Finset.card_map, hsub_map K₀ hK₀_sub, hK₀_card]
      rw [hstab_eq]
      exact (Nat.mul_le_mul_left _ (by
          rw [← hsub_card, Fintype.card_coe]
          exact Nat.choose_le_choose _ hS_comp_ge)).trans
        (card_perm_map_eq_mul_choose_le (sub K₀) (sub K_rem))
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun π_sub _ hπ =>
        hKr fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hπ ▸ hy)
          simpa only [Equiv.coe_toEmbedding, Equiv.Perm.ofSubtype_apply_of_mem π_sub (hK₀_sub hx)]
            using (π_sub ⟨x, hK₀_sub hx⟩).property), zero_mul]
      exact Nat.zero_le _
  have hval_le (π_sub : Equiv.Perm ↥S_comp) :
      (Finset.univ.filter fun δ : Fin U → Fin V =>
          (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt).card *
        V ^ (n + 2 * m - g) ≤ Fintype.card (Fin U → Fin V) := by
    let τ := Equiv.Perm.ofSubtype π_sub
    let U_cov := (s.activeKeys t₀ ht₀_n).map τ.toEmbedding ∪
      (s.insertedSet t₀ m ht₀).map τ.toEmbedding ∪ B
    have hU_cov_card : U_cov.card = n + 2 * m - g := by
      have hAB := Finset.card_union_add_card_inter (s.insertedSet t₀ m ht₀) B
      rw [card_insertedSet s ht₀, hB_card, hAB_card] at hAB
      have hmap : U_cov =
          (s.activeKeys t₀ ht₀_n ∪ (s.insertedSet t₀ m ht₀ ∪ B)).map τ.toEmbedding := by
        simp only [U_cov, τ, Finset.union_assoc, Finset.map_union, hB_fix π_sub]
      rw [hmap, Finset.card_map, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨((ctx.hdisj s).mono_left (ctx.hA s)).symm, ((ctx.hdisj s).mono_left hB_pool).symm⟩),
        card_activeKeys s ht₀_n]
      omega
    have hfilt : (Finset.univ.filter fun δ : Fin U → Fin V =>
          (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt) =
        Finset.univ.filter fun δ : Fin U → Fin V =>
          (fun u => if u ∈ U_cov then some (s.kv (τ.symm u) + δ u) else none) = kv_opt :=
      Finset.filter_congr fun δ _ => by
        rw [hactG]
        dsimp only [target8]
        rw [actSeed8Equiv_activeKeys, actSeed8Equiv_insertedSet]
        rfl
    rw [hfilt]
    simpa only [Fintype.card_fin, hU_cov_card] using
      card_filter_add_restr_eq_mul_pow_le U_cov (fun u => s.kv (τ.symm u)) kv_opt
  have hsplit_sum : (Finset.univ.filter fun γ : G =>
        target8 t₀ m ht₀ (actG γ (s, B)) = (K_rem, kv_opt)).card =
      ∑ π_sub ∈ stab,
        (Finset.univ.filter fun δ : Fin U → Fin V =>
          (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).2 = kv_opt).card := by
    have hfst (π_sub : Equiv.Perm ↥S_comp) (δ : Fin U → Fin V) :
        (target8 t₀ m ht₀ (actG (π_sub, δ) (s, B))).1 =
          K₀.map (Equiv.Perm.ofSubtype π_sub).toEmbedding := by
      simp only [hactG, target8, K₀, actSeed8Equiv_activeKeys, actSeed8Equiv_deletedSet,
        Finset.map_sdiff]
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π_sub _ => ?_
    by_cases h : K₀.map (Equiv.Perm.ofSubtype π_sub).toEmbedding = K_rem
    · simp only [Prod.ext_iff, hfst, h, true_and, ↓reduceIte, Finset.card_filter]
    · simp only [Prod.ext_iff, hfst, h, false_and, ↓reduceIte, Finset.sum_const_zero]
  dsimp only [M_nat, G]
  rw [Fintype.card_prod, hsplit_sum, mul_comm ((U - 3 * m).choose (n - m)), ← mul_assoc,
    Finset.sum_mul]
  refine (Nat.mul_le_mul_right _ ((Finset.sum_le_sum fun π_sub _ => hval_le π_sub).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul]))).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ hstab_le

end Cslib.DataStructure.Dictionary.CellProbe
