/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

/-!
# Capacitated Bipartite Subgraph Theorem (Generalized Hakimi–Hall)

A self-contained shortest-augmenting-chain proof of the capacitated bipartite subgraph theorem:
given a finite bipartite graph `G ⊆ E × V`, uniform edge capacity `L`, and vertex demands
`r : V → ℕ`, if every subset `U ⊆ V` satisfies
`∑ v ∈ U, r v ≤ ∑ e : E, min L |{v ∈ U | (e, v) ∈ G}|`,
then there exists a subgraph `M ⊆ G` with `deg_M(e) ≤ L` for all `e : E` and `deg_M(v) = r v`
for all `v : V`.

## Main results

- `exists_capacitated_subgraph`: existence of a capacity-`L`, demand-`r` bipartite subgraph.
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem card_filter_sdiff_union {α : Type*} [DecidableEq α]
    {M rem add : Finset α} (hrem : rem ⊆ M) (hdisj : Disjoint (M \ rem) add)
    (P : α → Prop) [DecidablePred P] :
    (((M \ rem) ∪ add).filter P).card =
      ((M.filter P).card - (rem.filter P).card) + (add.filter P).card := by
  have hdisjP : Disjoint ((M \ rem).filter P) (add.filter P) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfs : (M \ rem).filter P = (M.filter P) \ (rem.filter P) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjP, hfs, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.filter_subset_filter P hrem)]

private def HasAugChain {E V : Type*} [DecidableEq E] [DecidableEq V]
    (G M : Finset (E × V)) (L : ℕ) (v₀ : V) (k : ℕ) : Prop :=
  ∃ (vs : Fin (k + 1) → V) (es : Fin k → E) (eEnd : E),
    vs 0 = v₀ ∧
    (∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M) ∧
    (eEnd, vs (Fin.last k)) ∈ G \ M ∧ (M.filter fun p => p.1 = eEnd).card < L

private theorem augChain_shortcut_tail {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {k a b : ℕ}
    (hab : a < b) (hb : b ≤ k)
    (vs : Fin (k + 1) → V) (es : Fin k → E)
    (hchain : ∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M)
    (idxV : Fin (k - (b - a) + 1) → Fin (k + 1)) (idxE : Fin (k - (b - a)) → Fin k)
    (hidxV_hi : ∀ j : Fin (k - (b - a) + 1), a < j.val → idxV j = ⟨j.val + (b - a), by omega⟩)
    (hidxE_hi : ∀ j : Fin (k - (b - a)), a ≤ j.val → idxE j = ⟨j.val + (b - a), by omega⟩)
    {j : Fin (k - (b - a))} (hja : a < j.val) :
    (es (idxE j), vs (idxV j.castSucc)) ∈ G \ M ∧ (es (idxE j), vs (idxV j.succ)) ∈ M := by
  have hE : idxE j = ⟨j.val + (b - a), by omega⟩ := hidxE_hi j (by omega)
  have hV1 : idxV j.castSucc = (⟨j.val + (b - a), by omega⟩ : Fin k).castSucc :=
    (hidxV_hi j.castSucc hja).trans (Fin.ext rfl)
  have hV2 : idxV j.succ = (⟨j.val + (b - a), by omega⟩ : Fin k).succ :=
    (hidxV_hi j.succ (by simp only [Fin.val_succ]; omega)).trans
      (Fin.ext (by simp only [Fin.val_succ]; omega))
  rw [hE, hV1, hV2]
  exact hchain ⟨j.val + (b - a), by omega⟩

private theorem fin_injective_of_lt_ne {α : Type*} {n : ℕ} {f : Fin n → α}
    (hlt : ∀ a b : Fin n, a.val < b.val → f a ≠ f b) : Function.Injective f := fun i j hEq => by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt i j h hEq
  · exact hlt j i h hEq.symm

private def shortcutIdx (k a b : ℕ) (_hb : b ≤ k) (j : Fin (k - (b - a))) : Fin k :=
  if j.val < a then ⟨j.val, by omega⟩ else ⟨j.val + (b - a), by omega⟩

private def shortcutIdxV (k cut shift : ℕ) (_h : shift ≤ k) (j : Fin (k - shift + 1)) :
    Fin (k + 1) :=
  if j.val < cut then ⟨j.val, by omega⟩ else ⟨j.val + shift, by omega⟩

private theorem shortcutIdxV_last {k cut shift : ℕ} (hshift : shift ≤ k) (hcut : cut ≤ k - shift) :
    shortcutIdxV k cut shift hshift (Fin.last (k - shift)) = Fin.last k := by
  apply Fin.ext; simp only [shortcutIdxV, Fin.val_last]; split_ifs <;> (dsimp only; omega)

private theorem augChain_edges_inj {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {L : ℕ} {v₀ : V} {k : ℕ}
    (ih : ∀ k' < k, ¬ HasAugChain G M L v₀ k')
    {vs : Fin (k + 1) → V} {es : Fin k → E} {eEnd : E}
    (hvs0 : vs 0 = v₀)
    (hchain : ∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M)
    (hend_mem : (eEnd, vs (Fin.last k)) ∈ G \ M)
    (hend_deg : (M.filter fun p => p.1 = eEnd).card < L) :
    Function.Injective es :=
  fin_injective_of_lt_ne fun a b hab heab => by
    let idxV := shortcutIdxV k (a.val + 1) (b.val - a.val) (by omega)
    let idxE := shortcutIdx k a.val b.val (by omega)
    refine ih (k - (b.val - a.val)) (by omega)
      ⟨fun j => vs (idxV j), fun j => es (idxE j), eEnd, ?_, ?_, ?_, hend_deg⟩
    · simp only [idxV, shortcutIdxV, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]; exact hvs0
    · intro j
      by_cases hja : j.val < a.val
      · have hj1 : j.val < a.val + 1 := by omega
        have hj2 : j.val + 1 < a.val + 1 := by omega
        simp only [idxV, idxE, shortcutIdxV, shortcutIdx, hja, hj1, hj2, ↓reduceIte,
          Fin.val_castSucc, Fin.val_succ]
        exact hchain ⟨j.val, by omega⟩
      · by_cases hjeq : j.val = a.val
        · have hE : idxE j = b :=
            Fin.ext (by simp only [idxE, shortcutIdx, hja, ↓reduceIte]; omega)
          have hV1 : idxV j.castSucc = a.castSucc :=
            Fin.ext (by
              dsimp only [idxV, shortcutIdxV]; split_ifs <;> simp only [Fin.val_castSucc] at * <;>
                omega)
          have hV2 : idxV j.succ = b.succ :=
            Fin.ext (by
              dsimp only [idxV, shortcutIdxV]; split_ifs <;> simp only [Fin.val_succ] at * <;>
                omega)
          dsimp only; rw [hE, hV1, hV2]
          exact ⟨heab ▸ (hchain a).1, (hchain b).2⟩
        · exact augChain_shortcut_tail hab (by omega) vs es hchain idxV idxE
            (fun m hm => by simp only [idxV, shortcutIdxV, show ¬ m.val < a.val + 1 by omega,
              ↓reduceIte])
            (fun m hm => by simp only [idxE, shortcutIdx, not_lt.mpr hm, ↓reduceIte]) (by omega)
    · dsimp only [idxV]; rw [shortcutIdxV_last _ (by omega)]; exact hend_mem

private theorem augChain_verts_inj {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {L : ℕ} {v₀ : V} {k : ℕ}
    (ih : ∀ k' < k, ¬ HasAugChain G M L v₀ k')
    {vs : Fin (k + 1) → V} {es : Fin k → E} {eEnd : E}
    (hvs0 : vs 0 = v₀)
    (hchain : ∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M)
    (hend_mem : (eEnd, vs (Fin.last k)) ∈ G \ M)
    (hend_deg : (M.filter fun p => p.1 = eEnd).card < L) :
    Function.Injective vs :=
  fin_injective_of_lt_ne fun a b hab hvab => by
    let idxV := shortcutIdxV k a.val (b.val - a.val) (by omega)
    let idxE := shortcutIdx k a.val b.val (by omega)
    refine ih (k - (b.val - a.val)) (by omega)
      ⟨fun j => vs (idxV j), fun j => es (idxE j), eEnd, ?_, ?_, ?_, hend_deg⟩
    · dsimp only [idxV, shortcutIdxV]
      by_cases h : (0 : Fin (k - (b.val - a.val) + 1)).val < a.val
      · simp only [h, ↓reduceIte]; exact hvs0
      · simp only [h, ↓reduceIte]
        have ha0 : a.val = 0 := by simp only [Fin.val_zero] at h; omega
        have hbeq : (⟨(0 : Fin (k - (b.val - a.val) + 1)).val + (b.val - a.val), by omega⟩ :
            Fin (k + 1)) = b :=
          Fin.ext (by simp only [Fin.val_zero, zero_add, ha0, Nat.sub_zero])
        rw [hbeq, ← hvab, show a = 0 from Fin.ext ha0]; exact hvs0
    · intro j
      by_cases hja : j.val < a.val
      · by_cases hj1 : j.val + 1 < a.val
        · simp only [idxV, idxE, shortcutIdxV, shortcutIdx, hja, hj1, ↓reduceIte,
            Fin.val_castSucc, Fin.val_succ]
          exact hchain ⟨j.val, by omega⟩
        · have hE : idxE j = ⟨j.val, by omega⟩ :=
            Fin.ext (by simp only [idxE, shortcutIdx, hja, ↓reduceIte])
          have hV1 : idxV j.castSucc = (⟨j.val, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by simp only [idxV, shortcutIdxV, Fin.val_castSucc, hja, ↓reduceIte])
          have hV2 : idxV j.succ = b :=
            Fin.ext (by
              dsimp only [idxV, shortcutIdxV]; split_ifs <;> simp only [Fin.val_succ] at * <;>
                omega)
          have haeq : (⟨j.val, by omega⟩ : Fin k).succ = a :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          dsimp only; rw [hE, hV1, hV2, ← hvab]
          have hstep := hchain ⟨j.val, by omega⟩
          have h2 := hstep.2
          rw [haeq] at h2
          exact ⟨hstep.1, h2⟩
      · by_cases hjeq : j.val = a.val
        · have hE : idxE j = ⟨j.val + (b.val - a.val), by omega⟩ :=
            Fin.ext (by simp only [idxE, shortcutIdx, hja, ↓reduceIte])
          have hV1 : idxV j.castSucc = (⟨j.val + (b.val - a.val), by omega⟩ : Fin k).castSucc :=
            Fin.ext (by simp only [idxV, shortcutIdxV, Fin.val_castSucc, hja, ↓reduceIte])
          have hV2 : idxV j.succ = (⟨j.val + (b.val - a.val), by omega⟩ : Fin k).succ :=
            Fin.ext (by
              dsimp only [idxV, shortcutIdxV]; split_ifs <;> simp only [Fin.val_succ] at * <;>
                omega)
          dsimp only; rw [hE, hV1, hV2]
          exact hchain ⟨j.val + (b.val - a.val), by omega⟩
        · exact augChain_shortcut_tail hab (by omega) vs es hchain idxV idxE
            (fun m hm => by
              simp only [idxV, shortcutIdxV, not_lt.mpr (Nat.le_of_lt hm), ↓reduceIte])
            (fun m hm => by simp only [idxE, shortcutIdx, not_lt.mpr hm, ↓reduceIte]) (by omega)
    · dsimp only [idxV]; rw [shortcutIdxV_last _ (by omega)]; exact hend_mem

private theorem augFlip_degE_le {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {L k : ℕ}
    (hMdegE : ∀ e : E, (M.filter fun p => p.1 = e).card ≤ L)
    {vs : Fin (k + 1) → V} {es : Fin k → E} {eEnd : E}
    (hchain : ∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M)
    (hend_deg : (M.filter fun p => p.1 = eEnd).card < L)
    (hes_ne_end : ∀ t : Fin k, es t ≠ eEnd) (hes_inj : Function.Injective es)
    {rem add : Finset (E × V)}
    (hrem_def : rem = Finset.univ.image fun t : Fin k => (es t, vs t.succ))
    (hadd_def : add = insert (eEnd, vs (Fin.last k))
      (Finset.univ.image fun t : Fin k => (es t, vs t.castSucc)))
    (hrem_sub : rem ⊆ M) (hdisj : Disjoint (M \ rem) add) (e : E) :
    (((M \ rem) ∪ add).filter fun p => p.1 = e).card ≤ L := by
  rw [card_filter_sdiff_union hrem_sub hdisj]
  by_cases heEnd : e = eEnd
  · subst heEnd
    have hEq : add.filter (fun p => p.1 = e) = {(e, vs (Fin.last k))} := by
      ext p
      simp only [hadd_def, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, rfl⟩⟩
      rintro ⟨rfl | ⟨t, rfl⟩, hpe⟩
      · rfl
      · exact absurd hpe (hes_ne_end t)
    rw [hEq, Finset.card_singleton]; omega
  · by_cases heEx : ∃ t : Fin k, es t = e
    · rcases heEx with ⟨t, rfl⟩
      have hrem_e : rem.filter (fun p => p.1 = es t) = {(es t, vs t.succ)} := by
        ext p
        simp only [hrem_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        exact ⟨by rintro ⟨⟨t', rfl⟩, hpe⟩; rw [hes_inj hpe],
          by rintro rfl; exact ⟨⟨t, rfl⟩, rfl⟩⟩
      have hadd_e : add.filter (fun p => p.1 = es t) = {(es t, vs t.castSucc)} := by
        ext p
        simp only [hadd_def, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | ⟨t', rfl⟩, hpe⟩
                  · exact absurd hpe.symm (hes_ne_end t)
                  · rw [hes_inj hpe],
          by rintro rfl; exact ⟨Or.inr ⟨t, rfl⟩, rfl⟩⟩
      have hge1 : 1 ≤ (M.filter fun p => p.1 = es t).card :=
        Finset.card_pos.mpr ⟨(es t, vs t.succ), Finset.mem_filter.mpr ⟨(hchain t).2, rfl⟩⟩
      have hleL := hMdegE (es t)
      rw [hrem_e, hadd_e, Finset.card_singleton, Finset.card_singleton]; omega
    · have hadd_e : (add.filter fun p => p.1 = e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpe
        rcases Finset.mem_insert.mp (hadd_def ▸ hp) with rfl | hp'
        · exact heEnd hpe.symm
        · rcases Finset.mem_image.mp hp' with ⟨t, _, rfl⟩; exact heEx ⟨t, hpe⟩
      rw [hadd_e, add_zero]
      exact (Nat.sub_le _ _).trans (hMdegE e)

private theorem augFlip_degV_le {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {r : V → ℕ} {v₀ : V} {k : ℕ}
    (hMdegV : ∀ v : V, (M.filter fun p => p.2 = v).card ≤ r v)
    (hv₀ : (M.filter fun p => p.2 = v₀).card < r v₀)
    {vs : Fin (k + 1) → V} {es : Fin k → E} {eEnd : E}
    (hvs0 : vs 0 = v₀)
    (hchain : ∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M)
    (hvs_inj : Function.Injective vs)
    {rem add : Finset (E × V)}
    (hrem_def : rem = Finset.univ.image fun t : Fin k => (es t, vs t.succ))
    (hadd_def : add = insert (eEnd, vs (Fin.last k))
      (Finset.univ.image fun t : Fin k => (es t, vs t.castSucc)))
    (hrem_sub : rem ⊆ M) (hdisj : Disjoint (M \ rem) add) (v : V) :
    (((M \ rem) ∪ add).filter fun p => p.2 = v).card ≤ r v := by
  rw [card_filter_sdiff_union hrem_sub hdisj]
  by_cases hvEx : ∃ j : Fin (k + 1), vs j = v
  · rcases hvEx with ⟨j, rfl⟩
    have hadd_v : (add.filter fun p => p.2 = vs j).card = 1 := by
      by_cases hlast : j = Fin.last k
      · subst hlast
        have hEq : add.filter (fun p => p.2 = vs (Fin.last k)) = {(eEnd, vs (Fin.last k))} := by
          ext p
          simp only [hadd_def, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, rfl⟩⟩
          rintro ⟨rfl | ⟨t, rfl⟩, hpv⟩
          · rfl
          · have hval := congrArg Fin.val (hvs_inj hpv)
            simp only [Fin.val_castSucc, Fin.val_last] at hval; omega
        rw [hEq, Finset.card_singleton]
      · let t : Fin k := ⟨j.val, Fin.val_lt_last hlast⟩
        have hj_eq : j = t.castSucc := Fin.ext rfl
        rw [hj_eq]
        have hEq : add.filter (fun p => p.2 = vs t.castSucc) = {(es t, vs t.castSucc)} := by
          ext p
          simp only [hadd_def, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨?_, by rintro rfl; exact ⟨Or.inr ⟨t, rfl⟩, rfl⟩⟩
          rintro ⟨rfl | ⟨t', rfl⟩, hpv⟩
          · have hval := congrArg Fin.val (hvs_inj hpv)
            simp only [Fin.val_last, Fin.val_castSucc] at hval; omega
          · have : t' = t := Fin.ext (by
              simpa only [Fin.val_castSucc] using congrArg Fin.val (hvs_inj hpv))
            subst this; rfl
        rw [hEq, Finset.card_singleton]
    by_cases hj0 : j = 0
    · subst hj0; rw [hadd_v, hvs0]; omega
    · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
      let t : Fin k := ⟨j.val - 1, by omega⟩
      have hj_eq : j = t.succ := Fin.ext (by simp only [Fin.val_succ, t]; omega)
      rw [hj_eq] at hadd_v ⊢
      have hrem_v : rem.filter (fun p => p.2 = vs t.succ) = {(es t, vs t.succ)} := by
        ext p
        simp only [hrem_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        refine ⟨?_, by rintro rfl; exact ⟨⟨t, rfl⟩, rfl⟩⟩
        rintro ⟨⟨t', rfl⟩, hpv⟩
        have hval := congrArg Fin.val (hvs_inj hpv)
        simp only [Fin.val_succ] at hval
        have : t' = t := Fin.ext (by omega)
        subst this; rfl
      have hge1 : 1 ≤ (M.filter fun p => p.2 = vs t.succ).card :=
        Finset.card_pos.mpr ⟨(es t, vs t.succ), Finset.mem_filter.mpr ⟨(hchain t).2, rfl⟩⟩
      have hler := hMdegV (vs t.succ)
      rw [hrem_v, Finset.card_singleton, hadd_v]; omega
  · have hadd_v : (add.filter fun p => p.2 = v).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpv
      rcases Finset.mem_insert.mp (hadd_def ▸ hp) with rfl | hp'
      · exact hvEx ⟨Fin.last k, hpv⟩
      · rcases Finset.mem_image.mp hp' with ⟨t, _, rfl⟩; exact hvEx ⟨t.castSucc, hpv⟩
    rw [hadd_v, add_zero]
    exact (Nat.sub_le _ _).trans (hMdegV v)

private theorem no_augChain_of_max_valid {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {L : ℕ} {r : V → ℕ} {v₀ : V}
    (hMG : M ⊆ G) (hMdegE : ∀ e : E, (M.filter fun p => p.1 = e).card ≤ L)
    (hMdegV : ∀ v : V, (M.filter fun p => p.2 = v).card ≤ r v)
    (hv₀ : (M.filter fun p => p.2 = v₀).card < r v₀)
    (hMmax : ∀ M' : Finset (E × V), M' ⊆ G →
      (∀ e : E, (M'.filter fun p => p.1 = e).card ≤ L) →
      (∀ v : V, (M'.filter fun p => p.2 = v).card ≤ r v) → M'.card ≤ M.card)
    (k : ℕ) : ¬ HasAugChain G M L v₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rintro ⟨vs, es, eEnd, hvs0, hchain, hend_mem, hend_deg⟩
    have hes_ne_end : ∀ t : Fin k, es t ≠ eEnd := fun t hEq =>
      ih t.val t.isLt ⟨fun j => vs ⟨j.val, by omega⟩, fun j => es ⟨j.val, by omega⟩, eEnd,
        hvs0, fun j => hchain ⟨j.val, by omega⟩, hEq ▸ (hchain t).1, hend_deg⟩
    have hes_inj := augChain_edges_inj ih hvs0 hchain hend_mem hend_deg
    have hvs_inj := augChain_verts_inj ih hvs0 hchain hend_mem hend_deg
    let rem : Finset (E × V) := Finset.univ.image fun t : Fin k => (es t, vs t.succ)
    let add : Finset (E × V) :=
      insert (eEnd, vs (Fin.last k)) (Finset.univ.image fun t : Fin k => (es t, vs t.castSucc))
    let M' : Finset (E × V) := (M \ rem) ∪ add
    have hrem_sub : rem ⊆ M := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩; exact (hchain t).2
    have hadd_sub : add ⊆ G \ M := fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hend_mem
      · rcases Finset.mem_image.mp hp' with ⟨t, _, rfl⟩; exact (hchain t).1
    have hdisj : Disjoint (M \ rem) add :=
      Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
        (Finset.mem_sdiff.mp (hadd_sub hp₂)).2 (Finset.mem_sdiff.mp hp₁).1
    have hrem_card : rem.card = k := by
      have hinj : Function.Injective (fun t : Fin k => (es t, vs t.succ)) :=
        fun _ _ h => hes_inj (congrArg Prod.fst h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hadd_card : add.card = k + 1 := by
      have hnotmem : (eEnd, vs (Fin.last k)) ∉
          Finset.univ.image (fun t : Fin k => (es t, vs t.castSucc)) := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨t, _, hEq⟩
        exact hes_ne_end t (congrArg Prod.fst hEq)
      have hinj : Function.Injective (fun t : Fin k => (es t, vs t.castSucc)) :=
        fun _ _ h => hes_inj (congrArg Prod.fst h)
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    have hM'sub : M' ⊆ G :=
      Finset.union_subset (Finset.sdiff_subset.trans hMG) (hadd_sub.trans Finset.sdiff_subset)
    have hM'degE := augFlip_degE_le hMdegE hchain hend_deg hes_ne_end hes_inj rfl rfl hrem_sub hdisj
    have hM'degV := augFlip_degV_le hMdegV hv₀ hvs0 hchain hvs_inj rfl rfl hrem_sub hdisj
    have hM'card : M'.card = M.card + 1 := by
      have hrem_le : rem.card ≤ M.card := Finset.card_le_card hrem_sub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hrem_sub, hrem_card, hadd_card]; omega
    have hle := hMmax M' hM'sub hM'degE hM'degV
    omega

private theorem chain_of_reflTransGen {E V : Type*} [DecidableEq E] [DecidableEq V]
    {G M : Finset (E × V)} {v₀ v : V}
    (hv : Relation.ReflTransGen (fun v₁ v₂ => ∃ e : E, (e, v₁) ∈ G \ M ∧ (e, v₂) ∈ M) v₀ v) :
    ∃ (k : ℕ) (vs : Fin (k + 1) → V) (es : Fin k → E),
      vs 0 = v₀ ∧ vs (Fin.last k) = v ∧
      ∀ t : Fin k, (es t, vs t.castSucc) ∈ G \ M ∧ (es t, vs t.succ) ∈ M := by
  induction hv with
  | refl =>
    exact ⟨0, fun _ => v₀, fun t => False.elim (Nat.not_lt_zero _ t.isLt), rfl, rfl,
      fun t => False.elim (Nat.not_lt_zero _ t.isLt)⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨k, vs, es, hv0, hvk, hch⟩
    rcases hbc with ⟨e, heb, hec⟩
    refine ⟨k + 1,
      fun j => if h : j.val ≤ k then vs ⟨j.val, Nat.lt_succ_of_le h⟩ else c,
      fun t => if h : t.val < k then es ⟨t.val, h⟩ else e,
      by simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hv0,
      by simp only [Fin.val_last, Nat.not_succ_le_self, ↓reduceDIte],
      fun t => ?_⟩
    by_cases ht : t.val < k
    · have ht1 : t.val ≤ k := Nat.le_of_lt ht
      have ht2 : t.val + 1 ≤ k := ht
      simp only [ht, ht1, ht2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
      exact hch ⟨t.val, ht⟩
    · have hteq : t.val = k := by omega
      have ht1 : t.val ≤ k := by omega
      have ht2 : ¬ (t.val + 1 ≤ k) := by omega
      simp only [ht, ht1, ht2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
      have hlast : (⟨t.val, Nat.lt_succ_of_le ht1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hteq
      rw [hlast, hvk]
      exact ⟨heb, hec⟩

private theorem sum_degV_eq_sum_filter_mem {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (M : Finset (E × V)) (U : Finset V) :
    ∑ v ∈ U, (M.filter fun p => p.2 = v).card = ∑ e : E, (U.filter fun v => (e, v) ∈ M).card := by
  have h1 : ∀ v : V, (M.filter fun p => p.2 = v).card = ∑ e : E, if (e, v) ∈ M then 1 else 0 :=
    fun v => by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpM, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpM⟩
      · intro p₁ hp₁ p₂ hp₂ h
        exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      · intro e he
        exact ⟨(e, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2, rfl⟩, rfl⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm

/-- **Capacitated Bipartite Subgraph Theorem (Generalized Hakimi–Hall):**
if every `U ⊆ V` satisfies `∑ v ∈ U, r v ≤ ∑ e : E, min L |{v ∈ U | (e, v) ∈ G}|`,
then `G` contains a subgraph `M` with left-degrees `≤ L` and exact right-degrees `r`. -/
theorem exists_capacitated_subgraph {E V : Type*} [Fintype E] [Finite V]
    [DecidableEq E] [DecidableEq V]
    (G : Finset (E × V)) (L : ℕ) (r : V → ℕ)
    (hHall : ∀ U : Finset V, ∑ v ∈ U, r v ≤ ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card) :
    ∃ M : Finset (E × V), M ⊆ G ∧
      (∀ e : E, (M.filter fun p => p.1 = e).card ≤ L) ∧
      (∀ v : V, (M.filter fun p => p.2 = v).card = r v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Valid (M : Finset (E × V)) : Prop :=
    M ⊆ G ∧ (∀ e : E, (M.filter fun p => p.1 = e).card ≤ L) ∧
      (∀ v : V, (M.filter fun p => p.2 = v).card ≤ r v)
  let cand : Finset (Finset (E × V)) := G.powerset.filter (fun M => Valid M)
  have hempty : (∅ : Finset (E × V)) ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.empty_subset _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  obtain ⟨M, hMcand, hMmax⟩ := Finset.exists_max_image cand Finset.card ⟨∅, hempty⟩
  rcases (Finset.mem_filter.mp hMcand).2 with ⟨hMG, hMdegE, hMdegV⟩
  suffices hsat : ∀ v : V, (M.filter fun p => p.2 = v).card = r v from ⟨M, hMG, hMdegE, hsat⟩
  by_contra hnot
  have hex : ∃ v₀ : V, (M.filter fun p => p.2 = v₀).card < r v₀ := by
    by_contra hno
    exact hnot fun v => le_antisymm (hMdegV v) (by
      by_contra hlt; exact hno ⟨v, Nat.lt_of_not_ge hlt⟩)
  rcases hex with ⟨v₀, hv₀⟩
  have hno_aug : ∀ k : ℕ, ¬ HasAugChain G M L v₀ k :=
    no_augChain_of_max_valid hMG hMdegE hMdegV hv₀ fun M' h1 h2 h3 =>
      hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h1, h2, h3⟩)
  let step : V → V → Prop := fun v₁ v₂ => ∃ e : E, (e, v₁) ∈ G \ M ∧ (e, v₂) ∈ M
  let U : Finset V := Finset.univ.filter fun v => Relation.ReflTransGen step v₀ v
  let F : Finset E := Finset.univ.filter fun e => ∃ v ∈ U, (e, v) ∈ G \ M
  have hv₀U : v₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hFsat : ∀ e ∈ F, (M.filter fun p => p.1 = e).card = L := fun e heF => by
    rcases (Finset.mem_filter.mp heF).2 with ⟨v, hvU, hev⟩
    refine le_antisymm (hMdegE e) (by
      by_contra hlt
      obtain ⟨k, vs, es, hvs0, hvsk, hch⟩ := chain_of_reflTransGen (Finset.mem_filter.mp hvU).2
      exact hno_aug k ⟨vs, es, e, hvs0, hch, hvsk ▸ hev, Nat.lt_of_not_ge hlt⟩)
  have hmin_le : ∀ e : E, min L (U.filter fun v => (e, v) ∈ G).card ≤
      (U.filter fun v => (e, v) ∈ M).card := fun e => by
    by_cases heF : e ∈ F
    · refine le_trans (Nat.min_le_left _ _) ?_
      rw [← hFsat e heF]
      rcases (Finset.mem_filter.mp heF).2 with ⟨u, huU, heu⟩
      have hsub : (M.filter fun p => p.1 = e).image Prod.snd ⊆ U.filter (fun v => (e, v) ∈ M) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨⟨e', v'⟩, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpM, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (Finset.mem_filter.mp huU).2 ⟨e', heu, hpM⟩⟩, hpM⟩
      have hinj : Set.InjOn Prod.snd (M.filter fun p => p.1 = e : Set (E × V)) :=
        fun p₁ hp₁ p₂ hp₂ h =>
          Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
      exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
    · refine le_trans (Nat.min_le_right _ _) (Finset.card_le_card fun v hv => ?_)
      rcases Finset.mem_filter.mp hv with ⟨hvU, hevG⟩
      refine Finset.mem_filter.mpr ⟨hvU, by_contra fun hnvM =>
        heF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvU, Finset.mem_sdiff.mpr ⟨hevG, hnvM⟩⟩)⟩
  have hsum_lt : ∑ v ∈ U, (M.filter fun p => p.2 = v).card < ∑ v ∈ U, r v :=
    Finset.sum_lt_sum (fun v _ => hMdegV v) ⟨v₀, hv₀U, hv₀⟩
  have hge : ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card ≤
      ∑ v ∈ U, (M.filter fun p => p.2 = v).card := by
    rw [sum_degV_eq_sum_filter_mem]
    exact Finset.sum_le_sum fun e _ => hmin_le e
  have hH := hHall U
  omega

end Cslib.MachineLearning.PACLearning
