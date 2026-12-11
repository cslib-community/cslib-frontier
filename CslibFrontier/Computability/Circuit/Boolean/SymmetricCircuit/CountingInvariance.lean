/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.Basic
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Counting-game invariance of symmetric threshold circuits

This module proves counting-game invariance for arbitrary-depth symmetric relational threshold
circuits (after [AndersonDawar2017]  —
Source→Lean: translation of bounded-support symmetric threshold circuits to counting logic /
bijective pebble-game invariance → `eval_eq_of_bijPebbleWinsForever`, `eval_eq_of_size_lt_choose`;
using the infinite `w`-pebble bijective game `Cslib.Logic.FO.BijPebbleWinsForever`, [Hella1996]):
if `C` is a symmetric circuit (`C.IsSymmetric`) on `n` vertices in which every gate has an
`Alt`-support of size at most `k` (with `2 * k + 3 ≤ n`), and Duplicator wins the infinite
`w`-pebble bijective game between two `L`-structures `A` and `B` on `Fin n` with `2 * k ≤ w`, then
`C.eval A = C.eval B`.

Rather than passing through a rigidification transformation, the proof works directly with the
standard Anderson–Dawar symmetry definition `C.IsSymmetric` (`∀ π, ∃ φ, C.IsAut π φ`):

* Every gate `g` has stabilizer projection
  `C.autGateStabilizer g = {π | ∃ φ, C.IsAut π φ ∧ φ g = g}` of index at most `C.size`.
* Any two circuit automorphisms extending the same vertex permutation evaluate every gate
  identically (`RelCircuit.IsAut.evalGate_eq_of_same_perm`).
* In the inductive step at an internal gate `g` with `Alt`-support `S_g`, the subgroup
  `Γ = {(π, φ) ∈ C.autGroup | π ∈ altFixingSubgroup S_g ∧ φ g = g}` preserves `C.children g` and
  projects surjectively onto `G = altFixingSubgroup S_g`. Counting true children in each `Γ`-orbit
  reduces via uniform kernel-fiber sizes to counting valid `t`-tuples in `G`, which are matched
  bijectively by playing `t` rounds of the bijective pebble game.

Combining this invariance theorem with `exists_altSupport_of_index_lt_choose` from
`SupportTheorem.lean` yields `eval_eq_of_size_lt_choose`: no symmetric threshold circuit
(`C.IsSymmetric`) of size strictly less than `Nat.choose n (k + 1)` can separate two structures
that are equivalent in the infinite `w`-pebble bijective game (`2 * k ≤ w`,
`13 * (k + 1) ≤ n`).

## Main results

* `Cslib.Circuits.Boolean.SymmetricCircuit.evalGate_eq_of_bijPebbleWinsForever`: inductive
  gate-level invariance for symmetric circuits with `Alt`-supports of size `≤ k`.
* `Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_bijPebbleWinsForever`: symmetric circuits
  (`C.IsSymmetric`) with `Alt`-supports of size `≤ k` cannot distinguish structures equivalent in
  the infinite `w`-pebble bijective game (`2 * k ≤ w`, `2 * k + 3 ≤ n`).
* `Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_size_lt_choose`: symmetric circuits
  (`C.IsSymmetric`) of size `< Nat.choose n (k + 1)` cannot distinguish structures equivalent in
  the infinite `w`-pebble bijective game (`2 * k ≤ w`, `13 * (k + 1) ≤ n`).
-/

public section

universe u v

open FirstOrder Language Structure Cslib.Logic.FO

namespace Cslib.Circuits.Boolean.SymmetricCircuit

/-! ### Multi-step bijective pebble game -/

section MultiPebble

variable {L : Language.{u, v}} {M N : Type*} [L.Structure M] [L.Structure N]

/-- Lifting placed pebbles preserves a winning position of the infinite bijective pebble game. -/
private theorem bijPebbleWinsForever_of_subset {w : ℕ} {S T : Set (Fin w)} {a : Fin w → M}
    {b : Fin w → N} (hST : S ⊆ T) (h : BijPebbleWinsForever L T a b) :
    BijPebbleWinsForever L S a b := by
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth] at h ⊢
  obtain ⟨I, hI, hT⟩ := h
  refine ⟨fun S' a' b' => ∃ T', S' ⊆ T' ∧ I T' a' b', ⟨?_, ?_⟩, T, hST, hT⟩
  · rintro S' a' b' ⟨T', hsub, hIT⟩
    exact (hI.partialIsoOn hIT).mono hsub
  · rintro S' a' b' ⟨T', hsub, hIT⟩ i
    obtain ⟨f, hf⟩ := hI.step hIT i
    exact ⟨f, fun c => ⟨insert i T', Set.insert_subset_insert hsub, hf c⟩⟩

/-- One step of the infinite bijective pebble game. -/
private theorem bijPebbleWinsForever_move {w : ℕ} {S : Set (Fin w)} {a : Fin w → M}
    {b : Fin w → N} (h : BijPebbleWinsForever L S a b) (i : Fin w) :
    ∃ f : M ≃ N, ∀ c,
      BijPebbleWinsForever L (insert i S) (Function.update a i c) (Function.update b i (f c)) := by
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth] at h
  obtain ⟨I, hI, hS⟩ := h
  obtain ⟨f, hf⟩ := hI.step hS i
  exact ⟨f, fun c => genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.mpr ⟨I, hI, hf c⟩⟩

private theorem bijPebbleWinsForever_partialIsoOn {w : ℕ} {S : Set (Fin w)} {a : Fin w → M}
    {b : Fin w → N} (h : BijPebbleWinsForever L S a b) : PartialIsoOn L S a b :=
  (h.genPebbleWins 0).partialIsoOn

/-- Simultaneously update `a : Fin w → M` at the `t` positions `j 0, …, j (t - 1)` with values
`x 0, …, x (t - 1)`. -/
private def updateMany {w : ℕ} {α : Type*} :
    ∀ {t : ℕ}, (Fin w → α) → (Fin t → Fin w) → (Fin t → α) → (Fin w → α)
  | 0, a, _, _ => a
  | _ + 1, a, j, x => updateMany (Function.update a (j 0) (x 0)) (j ∘ Fin.succ) (x ∘ Fin.succ)

private theorem updateMany_apply_of_not_mem_range {w : ℕ} {α : Type*} :
    ∀ {t : ℕ} (a : Fin w → α) (j : Fin t → Fin w) (x : Fin t → α) {p : Fin w},
      p ∉ Set.range j → updateMany a j x p = a p
  | 0, _, _, _, _, _ => rfl
  | _ + 1, a, j, x, p, hp => by
    have hp0 : p ≠ j 0 := fun h => hp ⟨0, h.symm⟩
    have hps : p ∉ Set.range (j ∘ Fin.succ) := by
      rintro ⟨i, hi⟩
      exact hp ⟨i.succ, hi⟩
    rw [updateMany, updateMany_apply_of_not_mem_range _ _ _ hps, Function.update_of_ne hp0]

private theorem updateMany_apply_self {w : ℕ} {α : Type*} :
    ∀ {t : ℕ} (a : Fin w → α) {j : Fin t → Fin w} (_hj : Function.Injective j) (x : Fin t → α)
      (i : Fin t), updateMany a j x (j i) = x i
  | 0, _, _, _, _, i => i.elim0
  | _ + 1, a, j, hj, x, i => by
    rw [updateMany]
    refine Fin.cases ?_ ?_ i
    · have h0 : j 0 ∉ Set.range (j ∘ Fin.succ) := by
        rintro ⟨k, hk⟩
        exact Fin.succ_ne_zero k (hj hk)
      rw [updateMany_apply_of_not_mem_range _ _ _ h0, Function.update_self]
    · intro k
      have hj' : Function.Injective (j ∘ Fin.succ) := hj.comp (Fin.succ_injective _)
      exact updateMany_apply_self _ hj' (x ∘ Fin.succ) k

/-- Playing `t` consecutive rounds of the infinite bijective `w`-pebble game on pebble indices
`j 0, …, j (t - 1)` produces a bijection `Φ : (Fin t → M) ≃ (Fin t → N)` preserving winning
positions. -/
private theorem bijPebbleWinsForever_multi {w : ℕ} :
    ∀ {t : ℕ} {S : Set (Fin w)} {a : Fin w → M} {b : Fin w → N} (j : Fin t → Fin w),
      BijPebbleWinsForever L S a b →
      ∃ Φ : (Fin t → M) ≃ (Fin t → N), ∀ x : Fin t → M,
        BijPebbleWinsForever L (S ∪ Set.range j) (updateMany a j x) (updateMany b j (Φ x))
  | 0, S, a, b, j, h => by
    let e0 : (Fin 0 → M) ≃ (Fin 0 → N) :=
      { toFun := fun _ i => i.elim0
        invFun := fun _ i => i.elim0
        left_inv := fun x => funext fun i => i.elim0
        right_inv := fun y => funext fun i => i.elim0 }
    refine ⟨e0, fun x => ?_⟩
    have hrange : Set.range j = ∅ := Set.range_eq_empty_iff.mpr inferInstance
    simpa [updateMany, hrange] using h
  | t + 1, S, a, b, j, h => by
    obtain ⟨f₀, hf₀⟩ := bijPebbleWinsForever_move h (j 0)
    have hstep : ∀ c : M, ∃ Ψ : (Fin t → M) ≃ (Fin t → N), ∀ x' : Fin t → M,
        BijPebbleWinsForever L (insert (j 0) S ∪ Set.range (j ∘ Fin.succ))
          (updateMany (Function.update a (j 0) c) (j ∘ Fin.succ) x')
          (updateMany (Function.update b (j 0) (f₀ c)) (j ∘ Fin.succ) (Ψ x')) :=
      fun c => bijPebbleWinsForever_multi (j ∘ Fin.succ) (hf₀ c)
    choose Ψ hΨ using hstep
    let Φ : (Fin (t + 1) → M) ≃ (Fin (t + 1) → N) :=
      { toFun := fun x => Fin.cons (f₀ (x 0)) (Ψ (x 0) (x ∘ Fin.succ))
        invFun := fun y =>
          Fin.cons (f₀.symm (y 0)) ((Ψ (f₀.symm (y 0))).symm (y ∘ Fin.succ))
        left_inv := fun x => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro k
            have h0 : (Fin.cons (α := fun _ => N) (f₀ (x 0)) (Ψ (x 0) (x ∘ Fin.succ)) :
                Fin (t + 1) → N) 0 = f₀ (x 0) := by simp
            have htail : (Fin.cons (α := fun _ => N) (f₀ (x 0)) (Ψ (x 0) (x ∘ Fin.succ)) :
                Fin (t + 1) → N) ∘ Fin.succ =
                Ψ (x 0) (x ∘ Fin.succ) := by funext m; simp
            simp [h0, htail]
        right_inv := fun y => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro k
            have h0 : (Fin.cons (α := fun _ => M) (f₀.symm (y 0))
                ((Ψ (f₀.symm (y 0))).symm (y ∘ Fin.succ)) : Fin (t + 1) → M) 0 =
                f₀.symm (y 0) := by simp
            have htail : (Fin.cons (α := fun _ => M) (f₀.symm (y 0))
                ((Ψ (f₀.symm (y 0))).symm (y ∘ Fin.succ)) : Fin (t + 1) → M) ∘ Fin.succ =
                (Ψ (f₀.symm (y 0))).symm (y ∘ Fin.succ) := by funext m; simp
            simp [h0, htail] }
    have hset : insert (j 0) S ∪ Set.range (j ∘ Fin.succ) = S ∪ Set.range j := by
      ext p
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_range, Function.comp_apply]
      constructor
      · rintro ((rfl | hpS) | ⟨k, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl hpS
        · exact Or.inr ⟨k.succ, rfl⟩
      · rintro (hpS | ⟨i, rfl⟩)
        · exact Or.inl (Or.inr hpS)
        · refine Fin.cases (Or.inl (Or.inl rfl)) (fun k => Or.inr ⟨k, rfl⟩) i
    refine ⟨Φ, fun x => ?_⟩
    rw [← hset, updateMany, updateMany]
    have hΦ0 : Φ x 0 = f₀ (x 0) := by simp [Φ]
    have hΦtail : Φ x ∘ Fin.succ = Ψ (x 0) (x ∘ Fin.succ) := by funext k; simp [Φ]
    rw [hΦ0, hΦtail]
    exact hΨ (x 0) (x ∘ Fin.succ)

end MultiPebble

/-! ### Even-permutation extension and double-counting lemmas -/

section GroupCounting

/-- Given disjoint `S, D : Finset (Fin n)` with `S.card + D.card + 2 ≤ n`, an enumeration
`d : Fin t ≃ D`, and an injective tuple `z : Fin t → Fin n` disjoint from `S`, there exists an even
permutation `γ ∈ altFixingSubgroup S` sending `d i ↦ z i` for all `i`. -/
private theorem exists_altFixingSubgroup_extending {n t : ℕ} {S D : Finset (Fin n)}
    (hdisj : Disjoint S D) (hn : S.card + D.card + 2 ≤ n)
    (d : Fin t ≃ D) {z : Fin t → Fin n} (hz_inj : Function.Injective z)
    (hz_disj : ∀ i, z i ∉ S) :
    ∃ γ ∈ altFixingSubgroup S, ∀ i : Fin t, γ (d i).val = z i := by
  classical
  have ht_eq : t = D.card := by
    simpa [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr d
  let Z : Finset (Fin n) := Finset.univ.image z
  have hZ_card : Z.card = t := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj_Z : Disjoint S Z := by
    rw [Finset.disjoint_left]
    intro x hxS hxZ
    rcases Finset.mem_image.mp hxZ with ⟨i, _, rfl⟩
    exact hz_disj i hxS
  let A : Finset (Fin n) := S ∪ D
  let B : Finset (Fin n) := S ∪ Z
  have hA_card : A.card = S.card + D.card := Finset.card_union_of_disjoint hdisj
  have hB_card : B.card = S.card + D.card := by
    rw [Finset.card_union_of_disjoint hdisj_Z, hZ_card, ht_eq]
  have hcompl_card : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {x : Fin n // x ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hA_card, hB_card]
  let eC : {x : Fin n // x ∉ A} ≃ {x : Fin n // x ∉ B} := Fintype.equivOfCardEq hcompl_card
  let zEquiv : Fin t ≃ Z :=
    { toFun := fun i => ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
      invFun := fun y => (Finset.mem_image.mp y.property).choose
      left_inv := fun i => hz_inj (Finset.mem_image.mp (Finset.mem_image_of_mem z
        (Finset.mem_univ i))).choose_spec.2
      right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.property).choose_spec.2 }
  let γ₀ : Equiv.Perm (Fin n) :=
    { toFun := fun x =>
        if hxS : x ∈ S then x
        else if hxD : x ∈ D then z (d.symm ⟨x, hxD⟩)
        else (eC ⟨x, by simp [A, hxS, hxD]⟩).val
      invFun := fun y =>
        if hyS : y ∈ S then y
        else if hyZ : y ∈ Z then (d (zEquiv.symm ⟨y, hyZ⟩)).val
        else (eC.symm ⟨y, by simp [B, hyS, hyZ]⟩).val
      left_inv := fun x => by
        by_cases hxS : x ∈ S
        · simp [hxS]
        · by_cases hxD : x ∈ D
          · have hnotS : z (d.symm ⟨x, hxD⟩) ∉ S := hz_disj _
            have hmemZ : z (d.symm ⟨x, hxD⟩) ∈ Z :=
              Finset.mem_image_of_mem z (Finset.mem_univ _)
            have hzeq : zEquiv.symm ⟨z (d.symm ⟨x, hxD⟩), hmemZ⟩ = d.symm ⟨x, hxD⟩ :=
              zEquiv.symm_apply_apply (d.symm ⟨x, hxD⟩)
            simp [hxS, hxD, hnotS, hmemZ, hzeq]
          · have hnotB : (eC ⟨x, by simp [A, hxS, hxD]⟩).val ∉ B := (eC _).property
            have hnotS : (eC ⟨x, by simp [A, hxS, hxD]⟩).val ∉ S := fun h =>
              hnotB (Finset.mem_union_left Z h)
            have hnotZ : (eC ⟨x, by simp [A, hxS, hxD]⟩).val ∉ Z := fun h =>
              hnotB (Finset.mem_union_right S h)
            simp [hxS, hxD, hnotS, hnotZ]
      right_inv := fun y => by
        by_cases hyS : y ∈ S
        · simp [hyS]
        · by_cases hyZ : y ∈ Z
          · have hmemD : (d (zEquiv.symm ⟨y, hyZ⟩)).val ∈ D := (d _).property
            have hnotS : (d (zEquiv.symm ⟨y, hyZ⟩)).val ∉ S :=
              Finset.disjoint_right.mp hdisj hmemD
            have hzval : z (zEquiv.symm ⟨y, hyZ⟩) = y :=
              congrArg Subtype.val (zEquiv.apply_symm_apply ⟨y, hyZ⟩)
            simp [hyS, hyZ, hnotS, hmemD, hzval]
          · have hnotA : (eC.symm ⟨y, by simp [B, hyS, hyZ]⟩).val ∉ A := (eC.symm _).property
            have hnotS : (eC.symm ⟨y, by simp [B, hyS, hyZ]⟩).val ∉ S := fun h =>
              hnotA (Finset.mem_union_left D h)
            have hnotD : (eC.symm ⟨y, by simp [B, hyS, hyZ]⟩).val ∉ D := fun h =>
              hnotA (Finset.mem_union_right S h)
            simp [hyS, hyZ, hnotS, hnotD] }
  have hγ₀_fix : ∀ x ∈ S, γ₀ x = x := fun x hx => by simp [γ₀, hx]
  have hγ₀_map : ∀ i : Fin t, γ₀ (d i).val = z i := fun i => by
    have hnotS : (d i).val ∉ S := Finset.disjoint_right.mp hdisj (d i).property
    simp [γ₀, hnotS, (d i).property]
  rcases Int.units_eq_one_or (Equiv.Perm.sign γ₀) with hsign | hsign
  · exact ⟨γ₀, mem_altFixingSubgroup_iff.mpr ⟨hγ₀_fix, hsign⟩, hγ₀_map⟩
  · have hrem : 2 ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hA_card]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ A).card)
    rw [Finset.mem_sdiff] at hu hv
    let γ : Equiv.Perm (Fin n) := γ₀ * Equiv.swap u v
    refine ⟨γ, mem_altFixingSubgroup_iff.mpr ⟨fun x hx => ?_, ?_⟩, fun i => ?_⟩
    · have hxu : x ≠ u := fun h => hu.2 (Finset.mem_union_left D (h ▸ hx))
      have hxv : x ≠ v := fun h => hv.2 (Finset.mem_union_left D (h ▸ hx))
      simp [γ, Equiv.swap_apply_of_ne_of_ne hxu hxv, hγ₀_fix x hx]
    · simp [γ, map_mul, hsign, Equiv.Perm.sign_swap huv]
    · have hdu : (d i).val ≠ u := fun h => hu.2 (Finset.mem_union_right S (h ▸ (d i).property))
      have hdv : (d i).val ≠ v := fun h => hv.2 (Finset.mem_union_right S (h ▸ (d i).property))
      simp [γ, Equiv.swap_apply_of_ne_of_ne hdu hdv, hγ₀_map i]

/-- Orbit-stabilizer counting for a predicate `P` on the `Γ`-orbit of `h`. -/
private theorem card_filter_orbit_mul_eq {Γ β : Type*} [Group Γ] [Fintype Γ]
    [DecidableEq β] (act : Γ →* Equiv.Perm β) (h : β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun γ : Γ => act γ h = h).card *
      ((Finset.univ.image fun γ : Γ => act γ h).filter P).card =
      (Finset.univ.filter fun γ : Γ => P (act γ h)).card := by
  classical
  let O : Finset β := Finset.univ.image fun γ : Γ => act γ h
  let S_tr : Finset Γ := Finset.univ.filter fun γ => P (act γ h)
  let Stab : Finset Γ := Finset.univ.filter fun γ => act γ h = h
  have hmaps : ∀ γ ∈ S_tr, act γ h ∈ O.filter P := by
    intro γ hγ
    simp only [S_tr, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ γ), hγ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ y ∈ O.filter P,
      (S_tr.filter fun γ => act γ h = y).card = Stab.card := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases Finset.mem_image.mp hy.1 with ⟨γ₀, _, rfl⟩
    refine Finset.card_bij (fun γ _ => γ₀⁻¹ * γ) ?_ ?_ ?_
    · intro γ hγ
      simp only [S_tr, Stab, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      rw [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply, hγ.2, Equiv.Perm.inv_def,
        (act γ₀).symm_apply_apply]
    · intro γ₁ _ γ₂ _ hEq
      exact mul_left_cancel hEq
    · intro κ hκ
      simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      refine ⟨γ₀ * κ, ?_, by simp⟩
      simp only [S_tr, Finset.mem_filter, Finset.mem_univ, true_and]
      have hact : act (γ₀ * κ) h = act γ₀ h := by
        rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hκ]
      exact ⟨hact ▸ hy.2, hact⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Pulling a predicate back along a surjective homomorphism between finite groups multiplies
its cardinality by the kernel size. -/
private theorem card_filter_comap_surjective {Γ G : Type*} [Group Γ] [Group G]
    [Fintype Γ] [Fintype G] [DecidableEq G]
    (f : Γ →* G) (hf : Function.Surjective f) (P : G → Prop) [DecidablePred P] :
    (Finset.univ.filter fun γ : Γ => P (f γ)).card =
      (Finset.univ.filter fun γ : Γ => f γ = 1).card *
        (Finset.univ.filter P).card := by
  classical
  let S_tr : Finset Γ := Finset.univ.filter fun γ => P (f γ)
  let T : Finset G := Finset.univ.filter P
  let K : Finset Γ := Finset.univ.filter fun γ => f γ = 1
  have hmaps : ∀ γ ∈ S_tr, f γ ∈ T := by
    intro γ hγ
    simp only [S_tr, T, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact hγ
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ x ∈ T, (S_tr.filter fun γ => f γ = x).card = K.card := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨γ₀, rfl⟩ := hf x
    refine Finset.card_bij (fun γ _ => γ₀⁻¹ * γ) ?_ ?_ ?_
    · intro γ hγ
      simp only [S_tr, K, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      rw [map_mul, map_inv, hγ.2, inv_mul_cancel]
    · intro γ₁ _ γ₂ _ hEq
      exact mul_left_cancel hEq
    · intro κ hκ
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      refine ⟨γ₀ * κ, ?_, by simp⟩
      simp only [S_tr, Finset.mem_filter, Finset.mem_univ, true_and]
      have hf' : f (γ₀ * κ) = f γ₀ := by rw [map_mul, hκ, mul_one]
      exact ⟨hf' ▸ hx, hf'⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Counting elements of a disjoint `Finset.biUnion` satisfying a predicate `P`. -/
private theorem card_filter_biUnion_eq_sum {α : Type*} [DecidableEq α]
    {Orbs : Finset (Finset α)} {T : Finset α}
    (hdisj : (Orbs : Set (Finset α)).PairwiseDisjoint id) (hbiUnion : Orbs.biUnion id = T)
    (P : α → Prop) [DecidablePred P] :
    (T.filter P).card = ∑ O ∈ Orbs, (O.filter P).card := by
  rw [← hbiUnion, Finset.filter_biUnion]
  exact Finset.card_biUnion fun O₁ hO₁ O₂ hO₂ hne =>
    (hdisj (Finset.mem_coe.mpr hO₁) (Finset.mem_coe.mpr hO₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Tuple-extension counting for a predicate `Q` on valid `t`-tuples avoiding `S`. -/
private theorem card_filter_tuples_mul_eq {n t : ℕ} {S D : Finset (Fin n)}
    (hdisj : Disjoint S D) (hn : S.card + D.card + 2 ≤ n) (d : Fin t ≃ D)
    (Q : (Fin t → Fin n) → Prop) [DecidablePred Q]
    [DecidablePred (· ∈ altFixingSubgroup S)]
    [DecidablePred (· ∈ altFixingSubgroup (S ∪ D))]
    [DecidablePred fun z : Fin t → Fin n => Function.Injective z ∧ (∀ i, z i ∉ S) ∧ Q z] :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π ∈ altFixingSubgroup (S ∪ D)).card *
      ((Finset.univ.filter fun z : Fin t → Fin n =>
          Function.Injective z ∧ (∀ i, z i ∉ S) ∧ Q z).card) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          π ∈ altFixingSubgroup S ∧ Q (fun i => π (d i).val)).card := by
  let T : Finset (Fin t → Fin n) :=
    Finset.univ.filter fun z => Function.Injective z ∧ (∀ i, z i ∉ S) ∧ Q z
  let E : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => π ∈ altFixingSubgroup S ∧ Q (fun i => π (d i).val)
  let F : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => π ∈ altFixingSubgroup (S ∪ D)
  have hmaps : ∀ π ∈ E, (fun i => π (d i).val) ∈ T := by
    intro π hπ
    simp only [E, T, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    have hfix := (mem_altFixingSubgroup_iff.mp hπ.1).1
    refine ⟨fun i₁ i₂ hEq => d.injective (Subtype.ext (π.injective hEq)), fun i hmem => ?_, hπ.2⟩
    have h1 : π (d i).val = π (π (d i).val) := (hfix _ hmem).symm
    have h2 : (d i).val = π (d i).val := π.injective h1
    exact Finset.disjoint_right.mp hdisj (d i).property (h2 ▸ hmem)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ z ∈ T,
      (E.filter fun π => (fun i => π (d i).val) = z).card = F.card := by
    intro z hz
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨γ₀, hγ₀G, hγ₀_map⟩ := exists_altFixingSubgroup_extending hdisj hn d hz.1 hz.2.1
    refine Finset.card_bij (fun π _ => γ₀⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [E, F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hG : γ₀⁻¹ * π ∈ altFixingSubgroup S :=
        (altFixingSubgroup S).mul_mem ((altFixingSubgroup S).inv_mem hγ₀G) hπ.1.1
      rw [mem_altFixingSubgroup_iff] at hG ⊢
      refine ⟨fun x hx => ?_, hG.2⟩
      rcases Finset.mem_union.mp hx with hxS | hxD
      · exact hG.1 x hxS
      · set i := d.symm ⟨x, hxD⟩
        have hdi : (d i).val = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hxD⟩)
        have hπi : π x = z i := by
          have := congrFun hπ.2 i
          simpa [hdi] using this
        have hγi : γ₀ x = z i := by simpa [hdi] using hγ₀_map i
        change γ₀⁻¹ (π x) = x
        rw [hπi, ← hγi, Equiv.Perm.inv_def, γ₀.symm_apply_apply]
    · intro π₁ _ π₂ _ hEq
      exact mul_left_cancel hEq
    · intro β hβ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      have hβS : β ∈ altFixingSubgroup S := altFixingSubgroup_anti Finset.subset_union_left hβ
      have hβD : ∀ x ∈ D, β x = x := fun x hx =>
        (mem_altFixingSubgroup_iff.mp hβ).1 x (Finset.mem_union_right S hx)
      have hmap : (fun i => (γ₀ * β) (d i).val) = z := by
        funext i
        change γ₀ (β (d i).val) = z i
        rw [hβD (d i).val (d i).property, hγ₀_map i]
      refine ⟨γ₀ * β, ?_, by simp⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨(altFixingSubgroup S).mul_mem hγ₀G hβS, hmap ▸ hz.2.2⟩, hmap⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

end GroupCounting

/-! ### Main counting-game invariance theorem -/

section MainTheorem

/-- Shared op-dispatch step: once `trueChildrenCount` agrees at `φA g` and `φB g` and the placed
pebbles form a partial isomorphism matching `πA ∘ e` with `πB ∘ e` on an `Alt`-support `S_g` of `g`,
the gate evaluations agree. -/
private theorem evalGate_eq_of_trueChildrenCount_eq {L : Language.{u, v}} {n w : ℕ}
    (C : RelCircuit L n) (A B : L.Structure (Fin n))
    {g : Fin C.size} {S_g : Finset (Fin n)} (hSg_alt : C.IsAltSupport g S_g)
    (hSg_n : S_g.card + 3 ≤ n) (e : Fin S_g.card ≃ S_g)
    {πA πB : Equiv.Perm (Fin n)} {φA φB : Equiv.Perm (Fin C.size)}
    (hφA : C.IsAut πA φA) (hφB : C.IsAut πB φB)
    (ι : Fin S_g.card ↪ Fin w) (S_peb : Set (Fin w)) (a b : Fin w → Fin n)
    (hι_mem : ∀ i, ι i ∈ S_peb) (ha_eq : ∀ i, a (ι i) = πA (e i).val)
    (hb_eq : ∀ i, b (ι i) = πB (e i).val)
    (hpi : @PartialIsoOn L (Fin n) (Fin n) A B w S_peb a b)
    (hcount_eq : C.trueChildrenCount A (φA g) = C.trueChildrenCount B (φB g)) :
    C.evalGate A (φA g) = C.evalGate B (φB g) := by
  rw [C.evalGate_eq A, C.evalGate_eq B, hφA.card_children, hφB.card_children, hcount_eq,
    hφA.1, hφB.1]
  cases hop : C.op g with
  | const c => rfl
  | eq u v =>
    have ⟨huS, hvS⟩ := C.mem_altSupport_of_op_eq hSg_alt hSg_n hop
    let iu := e.symm ⟨u, huS⟩
    let iv := e.symm ⟨v, hvS⟩
    have heu : (e iu).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, huS⟩)
    have hev : (e iv).val = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvS⟩)
    simp only [GateOp.map, GateOp.evalCount]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    rw [← heu, ← hev, ← ha_eq iu, ← ha_eq iv, ← hb_eq iu, ← hb_eq iv]
    exact @PartialIsoOn.eq_iff L (Fin n) (Fin n) A B w S_peb a b hpi
      (ι iu) (hι_mem iu) (ι iv) (hι_mem iv)
  | rel R args =>
    have hargsS : ∀ t, args t ∈ S_g := fun t =>
      C.mem_altSupport_of_op_rel hSg_alt hSg_n hop t
    let f : Fin _ → Fin w := fun t => ι (e.symm ⟨args t, hargsS t⟩)
    have haf : πA ∘ args = a ∘ f := by
      funext t
      simp only [Function.comp_apply, f, ha_eq]
      exact congrArg πA (congrArg Subtype.val (e.apply_symm_apply ⟨args t, hargsS t⟩)).symm
    have hbf : πB ∘ args = b ∘ f := by
      funext t
      simp only [Function.comp_apply, f, hb_eq]
      exact congrArg πB (congrArg Subtype.val (e.apply_symm_apply ⟨args t, hargsS t⟩)).symm
    simp only [GateOp.map, GateOp.evalCount]
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _), haf, hbf]
    exact @PartialIsoOn.relMap_iff L (Fin n) (Fin n) A B w S_peb a b hpi _ R f fun t => hι_mem _
  | not | and | or | maj | threshold _ => rfl

/-- The subgroup of circuit automorphisms whose domain permutation lies in `altFixingSubgroup S_g`
and whose gate permutation fixes `g`. -/
private def gateAltAutSubgroup {L : Language.{u, v}} {n : ℕ} (C : RelCircuit L n)
    (g : Fin C.size) (S_g : Finset (Fin n)) : Subgroup C.autGroup where
  carrier := {p | p.val.1 ∈ altFixingSubgroup S_g ∧ p.val.2 g = g}
  one_mem' := ⟨(altFixingSubgroup S_g).one_mem, rfl⟩
  mul_mem' {p₁ p₂} h₁ h₂ :=
    ⟨(altFixingSubgroup S_g).mul_mem h₁.1 h₂.1, by
      change p₁.val.2 (p₂.val.2 g) = g
      rw [show p₂.val.2 g = g from h₂.2]
      exact h₁.2⟩
  inv_mem' {p} h :=
    ⟨(altFixingSubgroup S_g).inv_mem h.1, by
      change p.val.2⁻¹ g = g
      have := congrArg (fun x => p.val.2⁻¹ x) (show p.val.2 g = g from h.2)
      simpa [Equiv.Perm.inv_def] using this.symm⟩

/-- Gate-action homomorphism of `gateAltAutSubgroup C g S_g` on `Fin C.size`. -/
private def gateAltAutAct {L : Language.{u, v}} {n : ℕ} (C : RelCircuit L n)
    (g : Fin C.size) (S_g : Finset (Fin n)) :
    gateAltAutSubgroup C g S_g →* Equiv.Perm (Fin C.size) where
  toFun p := p.val.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Domain-projection homomorphism of `gateAltAutSubgroup C g S_g` onto `altFixingSubgroup S_g`. -/
private def gateAltAutProj {L : Language.{u, v}} {n : ℕ} (C : RelCircuit L n)
    (g : Fin C.size) (S_g : Finset (Fin n)) :
    gateAltAutSubgroup C g S_g →* altFixingSubgroup S_g where
  toFun p := ⟨p.val.val.1, p.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- Partitioning `C.children g` into `gateAltAutSubgroup C g S_g`-orbits reduces equality of true
child counts to orbit-by-orbit equality. -/
private theorem card_filter_children_eq_of_orbit_eq {L : Language.{u, v}} {n : ℕ}
    (C : RelCircuit L n) (g : Fin C.size) (S_g : Finset (Fin n))
    (PA PB : Fin C.size → Prop) [DecidablePred PA] [DecidablePred PB]
    (horb : ∀ h ∈ C.children g,
      ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
          gateAltAutAct C g S_g p h).filter PA).card =
      ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
          gateAltAutAct C g S_g p h).filter PB).card) :
    ((C.children g).filter PA).card = ((C.children g).filter PB).card := by
  classical
  let act := gateAltAutAct C g S_g
  let orb (h : Fin C.size) : Finset (Fin C.size) := Finset.univ.image fun p => act p h
  have horb_sub : ∀ h ∈ C.children g, orb h ⊆ C.children g := by
    intro h hh y hy
    rcases Finset.mem_image.mp hy with ⟨p, -, rfl⟩
    have hp_aut : C.IsAut p.val.val.1 (act p) := (C.mem_autGroup_iff _).mp p.val.property
    have hmem : (act p) h ∈ C.children ((act p) g) := (hp_aut.mem_children_iff g h).mpr hh
    exact (congrArg (fun x => (act p) h ∈ C.children x) p.property.2).mp hmem
  have horb_eq_or_disj : ∀ h₁ h₂ : Fin C.size, orb h₁ = orb h₂ ∨ Disjoint (orb h₁) (orb h₂) := by
    intro h₁ h₂
    by_cases hdisj : Disjoint (orb h₁) (orb h₂)
    · exact Or.inr hdisj
    · left
      obtain ⟨y, hy₁, hy₂⟩ := Finset.not_disjoint_iff.mp hdisj
      rcases Finset.mem_image.mp hy₁ with ⟨p₁, -, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨p₂, -, hEq⟩
      ext z
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, rfl⟩
        refine ⟨q * p₁⁻¹ * p₂, ?_⟩
        rw [map_mul, map_mul, map_inv, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Function.comp_apply, hEq, Equiv.Perm.inv_def,
          (act p₁).symm_apply_apply]
      · rintro ⟨q, rfl⟩
        refine ⟨q * p₂⁻¹ * p₁, ?_⟩
        rw [map_mul, map_mul, map_inv, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Function.comp_apply, ← hEq, Equiv.Perm.inv_def,
          (act p₂).symm_apply_apply]
  let Orbs : Finset (Finset (Fin C.size)) := (C.children g).image orb
  have hdisj_orbs : (Orbs : Set (Finset (Fin C.size))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨h₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨h₂, _, rfl⟩
    exact (horb_eq_or_disj h₁ h₂).resolve_left hne
  have hbiUnion : Orbs.biUnion id = C.children g := by
    ext y
    simp only [Orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨h, hh, hEq⟩, hy⟩ => horb_sub h hh (hEq ▸ hy),
      fun hy => ⟨orb y, ⟨y, hy, rfl⟩, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩⟩
  rw [card_filter_biUnion_eq_sum hdisj_orbs hbiUnion PA,
    card_filter_biUnion_eq_sum hdisj_orbs hbiUnion PB]
  refine Finset.sum_congr rfl fun O hO => ?_
  rcases Finset.mem_image.mp hO with ⟨h, hh, rfl⟩
  exact horb h hh

/-- Pebble embedding for a child support `S_h` reusing pebbles `ι` on `S_h ∩ S_g` and fresh
pebbles `j` on `S_h \ S_g`. -/
private def childPebbleEmb {n w t : ℕ} {S_g S_h : Finset (Fin n)}
    (e : Fin S_g.card ≃ S_g) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (e_h : Fin S_h.card ≃ S_h) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι) :
    Fin S_h.card ↪ Fin w :=
  ⟨fun r =>
      if hr : (e_h r).val ∈ S_g then ι (e.symm ⟨(e_h r).val, hr⟩)
      else j (dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩),
    fun r₁ r₂ hEq => by
      dsimp only at hEq
      split_ifs at hEq with h1 h2 h2
      · exact e_h.injective (Subtype.ext (by
          have := congrArg Subtype.val (e.symm.injective (ι.injective hEq))
          exact this))
      · exact absurd ⟨_, hEq⟩ (hj_not_range _)
      · exact absurd ⟨_, hEq.symm⟩ (hj_not_range _)
      · exact e_h.injective (Subtype.ext (by
          have := congrArg Subtype.val (dEquiv.symm.injective (hj_inj hEq))
          exact this))⟩

private theorem childPebbleEmb_apply {n w t : ℕ} {S_g S_h : Finset (Fin n)}
    (e : Fin S_g.card ≃ S_g) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (e_h : Fin S_h.card ≃ S_h) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι)
    (r : Fin S_h.card) :
    childPebbleEmb e dEquiv e_h ι j hj_inj hj_not_range r =
      if hr : (e_h r).val ∈ S_g then ι (e.symm ⟨(e_h r).val, hr⟩)
      else j (dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩) := rfl

/-- Aligning updated pebble positions on `S_h = (S_h ∩ S_g) ∪ (S_h \ S_g)` with `(π * γ) ∘ e_h`. -/
private theorem updateMany_pebble_align {n w t : ℕ} {S_g S_h : Finset (Fin n)}
    (e : Fin S_g.card ≃ S_g) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (e_h : Fin S_h.card ≃ S_h) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι)
    (a : Fin w → Fin n) (π γ : Equiv.Perm (Fin n)) (v : Fin t → Fin n) (z : Fin t → Fin n)
    (ha_eq : ∀ i, a (ι i) = π (e i).val) (hv_eq : ∀ i, v i = π (z i))
    (hγ_G : γ ∈ altFixingSubgroup S_g) (hγ_map : ∀ i, γ (dEquiv i).val = z i)
    (r : Fin S_h.card) :
    updateMany a j v (childPebbleEmb e dEquiv e_h ι j hj_inj hj_not_range r) =
      (π * γ) (e_h r).val := by
  rw [childPebbleEmb_apply]
  by_cases hr : (e_h r).val ∈ S_g
  · simp only [hr, ↓reduceDIte]
    have hnotj : ι (e.symm ⟨(e_h r).val, hr⟩) ∉ Set.range j :=
      fun ⟨m, hm⟩ => hj_not_range m ⟨_, hm.symm⟩
    rw [updateMany_apply_of_not_mem_range _ _ _ hnotj, ha_eq]
    have hfix : γ (e_h r).val = (e_h r).val := (mem_altFixingSubgroup_iff.mp hγ_G).1 _ hr
    simp [Equiv.Perm.mul_apply, hfix]
  · simp only [hr, ↓reduceDIte]
    rw [updateMany_apply_self _ hj_inj, hv_eq]
    let idx := dEquiv.symm ⟨(e_h r).val, Finset.mem_sdiff.mpr ⟨(e_h r).property, hr⟩⟩
    have hdval : (dEquiv idx).val = (e_h r).val := congrArg Subtype.val (dEquiv.apply_symm_apply _)
    have hγval : γ (e_h r).val = z idx := by simpa [hdval] using hγ_map idx
    simp [Equiv.Perm.mul_apply, hγval, idx]

/-- The bijective-game tuple map `Φ₀ z = πB⁻¹ ∘ Φ(πA ∘ z)` preserves injectivity and disjointness
from the already-pebbled support `S_g`. -/
private theorem pebbleTupleEquiv_valid {L : Language.{u, v}} {n w t : ℕ}
    {A B : L.Structure (Fin n)} {S_g : Finset (Fin n)} (e : Fin S_g.card ≃ S_g)
    (πA πB : Equiv.Perm (Fin n)) (ι : Fin S_g.card ↪ Fin w) (j : Fin t → Fin w)
    (hj_inj : Function.Injective j) (hj_not_range : ∀ i : Fin t, j i ∉ Set.range ι)
    (a b : Fin w → Fin n) (ha_eq : ∀ i, a (ι i) = πA (e i).val)
    (hb_eq : ∀ i, b (ι i) = πB (e i).val)
    (Φ : (Fin t → Fin n) ≃ (Fin t → Fin n))
    (hΦ : ∀ v, @BijPebbleWinsForever L (Fin n) (Fin n) A B w
      (Set.range ι ∪ Set.range j) (updateMany a j v) (updateMany b j (Φ v)))
    (z : Fin t → Fin n) :
    let Φ₀ : (Fin t → Fin n) → (Fin t → Fin n) := fun z i => πB⁻¹ (Φ (fun m => πA (z m)) i)
    (Function.Injective z ∧ ∀ i, z i ∉ S_g) ↔
      (Function.Injective (Φ₀ z) ∧ ∀ i, Φ₀ z i ∉ S_g) := by
  intro Φ₀
  have hpi_z := @bijPebbleWinsForever_partialIsoOn L (Fin n) (Fin n) A B w _ _ _
    (hΦ fun m => πA (z m))
  have hΦ_eq : ∀ i, Φ (fun m => πA (z m)) i = πB (Φ₀ z i) := fun i => by
    simp only [Φ₀, Equiv.Perm.inv_def, πB.apply_symm_apply]
  have hzi_eq : ∀ i₁ i₂, z i₁ = z i₂ ↔ Φ₀ z i₁ = Φ₀ z i₂ := fun i₁ i₂ => by
    have h1 := @PartialIsoOn.eq_iff L (Fin n) (Fin n) A B w _ _ _ hpi_z
      (j i₁) (Or.inr ⟨i₁, rfl⟩) (j i₂) (Or.inr ⟨i₂, rfl⟩)
    rw [updateMany_apply_self _ hj_inj, updateMany_apply_self _ hj_inj,
      updateMany_apply_self _ hj_inj, updateMany_apply_self _ hj_inj, hΦ_eq, hΦ_eq] at h1
    exact ⟨fun h => πB.injective (h1.mp (congrArg πA h)),
      fun h => πA.injective (h1.mpr (congrArg πB h))⟩
  have hzi_mem : ∀ i p, z i = (e p).val ↔ Φ₀ z i = (e p).val := fun i p => by
    have h1 := @PartialIsoOn.eq_iff L (Fin n) (Fin n) A B w _ _ _ hpi_z
      (j i) (Or.inr ⟨i, rfl⟩) (ι p) (Or.inl ⟨p, rfl⟩)
    have hι_not_j : ι p ∉ Set.range j := fun ⟨m, hm⟩ => hj_not_range m ⟨p, hm.symm⟩
    rw [updateMany_apply_self _ hj_inj, updateMany_apply_self _ hj_inj,
      updateMany_apply_of_not_mem_range _ _ _ hι_not_j,
      updateMany_apply_of_not_mem_range _ _ _ hι_not_j, ha_eq p, hb_eq p, hΦ_eq] at h1
    exact ⟨fun h => πB.injective (h1.mp (congrArg πA h)),
      fun h => πA.injective (h1.mpr (congrArg πB h))⟩
  have hmem_iff : ∀ i, z i ∈ S_g ↔ Φ₀ z i ∈ S_g := fun i =>
    ⟨fun h => by
      let p := e.symm ⟨z i, h⟩
      have hep : z i = (e p).val := (congrArg Subtype.val (e.apply_symm_apply ⟨z i, h⟩)).symm
      exact ((hzi_mem i p).mp hep).symm ▸ (e p).property,
     fun h => by
      let p := e.symm ⟨Φ₀ z i, h⟩
      have hep : Φ₀ z i = (e p).val := (congrArg Subtype.val (e.apply_symm_apply ⟨Φ₀ z i, h⟩)).symm
      exact ((hzi_mem i p).mpr hep).symm ▸ (e p).property⟩
  exact ⟨fun ⟨hz_inj, hz_disj⟩ =>
      ⟨fun i₁ i₂ hEq => hz_inj ((hzi_eq i₁ i₂).mpr hEq),
        fun i hmem => hz_disj i ((hmem_iff i).mpr hmem)⟩,
    fun ⟨hΦ_inj, hΦ_disj⟩ =>
      ⟨fun i₁ i₂ hEq => hΦ_inj ((hzi_eq i₁ i₂).mp hEq),
        fun i hmem => hΦ_disj i ((hmem_iff i).mp hmem)⟩⟩

/-- If two elements of `altFixingSubgroup S_g` agree on `S_h \ S_g`, their ratio lies in
`altFixingSubgroup S_h`. -/
private theorem inv_mul_mem_altFixingSubgroup_of_agree_on_sdiff {n t : ℕ}
    {S_g S_h : Finset (Fin n)} (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    {γ₁ γ₂ : Equiv.Perm (Fin n)}
    (hγ₁ : γ₁ ∈ altFixingSubgroup S_g) (hγ₂ : γ₂ ∈ altFixingSubgroup S_g)
    (hagree : ∀ i, γ₁ (dEquiv i).val = γ₂ (dEquiv i).val) :
    γ₁⁻¹ * γ₂ ∈ altFixingSubgroup S_h := by
  have hG' : γ₁⁻¹ * γ₂ ∈ altFixingSubgroup S_g :=
    (altFixingSubgroup S_g).mul_mem ((altFixingSubgroup S_g).inv_mem hγ₁) hγ₂
  rw [mem_altFixingSubgroup_iff] at hG' ⊢
  refine ⟨fun x hx => ?_, hG'.2⟩
  by_cases hxS : x ∈ S_g
  · exact hG'.1 x hxS
  · let i := dEquiv.symm ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩
    have hdi : (dEquiv i).val = x := congrArg Subtype.val (dEquiv.apply_symm_apply _)
    change γ₁⁻¹ (γ₂ x) = x
    rw [← hdi, ← hagree i, Equiv.Perm.inv_def, γ₁.symm_apply_apply]

open scoped Classical in
/-- Orbit-counting transfer: if two `C`-automorphism-invariant predicates `PA, PB` on a child `h`
induce equinumerous sets of valid `D`-tuples (`D = S_h \ S_g`), then `PA` and `PB` hold equally
often on the `gateAltAutSubgroup C g S_g`-orbit of `h`. -/
private theorem card_filter_orbit_eq_of_tuple_card_eq {L : Language.{u, v}} {n t : ℕ}
    (C : RelCircuit L n) (g h : Fin C.size) {S_g S_h : Finset (Fin n)}
    (hSg_alt : C.IsAltSupport g S_g) (hSh_alt : C.IsAltSupport h S_h)
    (hn_SD : S_g.card + (S_h \ S_g).card + 2 ≤ n)
    (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (A B : L.Structure (Fin n)) (πA πB : Equiv.Perm (Fin n)) (φA φB : Equiv.Perm (Fin C.size))
    (hφA : C.IsAut πA φA) (hφB : C.IsAut πB φB)
    (htuple_eq :
      let G := altFixingSubgroup S_g
      let QA (z : Fin t → Fin n) : Prop :=
        ∃ γ ∈ G, (∀ i, γ (dEquiv i).val = z i) ∧
          ∃ ψ, C.IsAut γ ψ ∧ C.evalGate A (φA (ψ h)) = true
      let QB (z : Fin t → Fin n) : Prop :=
        ∃ γ ∈ G, (∀ i, γ (dEquiv i).val = z i) ∧
          ∃ ψ, C.IsAut γ ψ ∧ C.evalGate B (φB (ψ h)) = true
      haveI := Classical.decPred QA
      haveI := Classical.decPred QB
      (Finset.univ.filter fun z : Fin t → Fin n =>
        Function.Injective z ∧ (∀ i, z i ∉ S_g) ∧ QA z).card =
      (Finset.univ.filter fun z : Fin t → Fin n =>
        Function.Injective z ∧ (∀ i, z i ∉ S_g) ∧ QB z).card) :
    ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
        gateAltAutAct C g S_g p h).filter fun y => C.evalGate A (φA y) = true).card =
    ((Finset.univ.image fun p : gateAltAutSubgroup C g S_g =>
        gateAltAutAct C g S_g p h).filter fun y => C.evalGate B (φB y) = true).card := by
  classical
  let G := altFixingSubgroup S_g
  let Γ := gateAltAutSubgroup C g S_g
  let act := gateAltAutAct C g S_g
  let proj := gateAltAutProj C g S_g
  have hproj_surj : Function.Surjective proj := fun ⟨π, hπG⟩ => by
    obtain ⟨φ, hφ, hfix⟩ := (C.mem_autGateStabilizer_iff g π).mp (hSg_alt hπG)
    exact ⟨⟨⟨(π, φ), (C.mem_autGroup_iff _).mpr hφ⟩, hπG, hfix⟩, rfl⟩
  have hP_G_congr : ∀ {P : Fin C.size → Prop} {γ₁ γ₂ : Equiv.Perm (Fin n)},
      γ₁ ∈ G → γ₂ ∈ G → (∀ i, γ₁ (dEquiv i).val = γ₂ (dEquiv i).val) →
      (∃ ψ, C.IsAut γ₁ ψ ∧ P (ψ h)) → ∃ ψ, C.IsAut γ₂ ψ ∧ P (ψ h) := by
    rintro P γ₁ γ₂ hγ₁ hγ₂ hagree ⟨ψ₁, hψ₁, hP₁⟩
    have hmem := inv_mul_mem_altFixingSubgroup_of_agree_on_sdiff dEquiv hγ₁ hγ₂ hagree
    obtain ⟨θ, hθ, hθ_fix⟩ := (C.mem_autGateStabilizer_iff h _).mp (hSh_alt hmem)
    refine ⟨ψ₁ * θ, ?_, by change P (ψ₁ (θ h)); rwa [hθ_fix]⟩
    have hmul := hψ₁.mul hθ
    rwa [show γ₁ * (γ₁⁻¹ * γ₂) = γ₂ by group] at hmul
  have hcount_side (M : L.Structure (Fin n)) (πM : Equiv.Perm (Fin n))
      (φM : Equiv.Perm (Fin C.size)) (hφM : C.IsAut πM φM) :
      let PM (y : Fin C.size) : Prop := C.evalGate M (φM y) = true
      let PM_G (π : Equiv.Perm (Fin n)) : Prop := ∃ ψ, C.IsAut π ψ ∧ PM (ψ h)
      let QM (z : Fin t → Fin n) : Prop := ∃ γ ∈ G, (∀ i, γ (dEquiv i).val = z i) ∧ PM_G γ
      (Finset.univ.filter fun p : Γ => act p h = h).card *
          ((Finset.univ.image fun p : Γ => act p h).filter PM).card =
        (Finset.univ.filter fun p : Γ => proj p = 1).card *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
              π ∈ altFixingSubgroup (S_g ∪ S_h \ S_g)).card *
            (Finset.univ.filter fun z : Fin t → Fin n =>
              Function.Injective z ∧ (∀ i, z i ∉ S_g) ∧ QM z).card) := by
    intro PM PM_G QM
    have hP_proj : ∀ p : Γ, PM (act p h) ↔ PM_G (proj p).val := fun p => by
      have hp_aut : C.IsAut (proj p).val (act p) := (C.mem_autGroup_iff _).mp p.val.property
      exact ⟨fun hPM => ⟨act p, hp_aut, hPM⟩, fun ⟨ψ, hψ, hPM⟩ => by
        have heq := (hφM.mul hp_aut).evalGate_eq_of_same_perm (hφM.mul hψ) M h
        simpa [PM, act, Equiv.Perm.mul_apply] using heq.trans hPM⟩
    have hΓ_card : (Finset.univ.filter fun p : Γ => PM (act p h)).card =
        (Finset.univ.filter fun p : Γ => proj p = 1).card *
          (Finset.univ.filter fun x : G => PM_G x.val).card := by
      have hfilt : (Finset.univ.filter fun p : Γ => PM (act p h)) =
          Finset.univ.filter fun p : Γ => PM_G (proj p).val := by
        ext p
        simp [hP_proj]
      rw [hfilt]
      exact card_filter_comap_surjective proj hproj_surj (fun x : G => PM_G x.val)
    have hsub_card : (Finset.univ.filter fun x : G => PM_G x.val).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π ∈ G ∧ PM_G π).card :=
      Finset.card_bij (fun x _ => x.val) (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨x.property, hx⟩)
        (fun _ _ _ _ hEq => Subtype.ext hEq)
        (fun π hπ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          exact ⟨⟨π, hπ.1⟩, by simp [hπ.2], rfl⟩)
    have hG_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          π ∈ G ∧ QM (fun i => π (dEquiv i).val)).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π ∈ G ∧ PM_G π).card := by
      congr 1
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hπG =>
        ⟨fun ⟨γ, hγG, hγm, hP⟩ => hP_G_congr hγG hπG hγm hP,
          fun hP => ⟨π, hπG, fun _ => rfl, hP⟩⟩
    rw [card_filter_orbit_mul_eq act h PM, hΓ_card, hsub_card, ← hG_eq,
      card_filter_tuples_mul_eq Finset.disjoint_sdiff hn_SD dEquiv QM]
  have hstab_pos : 0 < (Finset.univ.filter fun p : Γ => act p h = h).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  have hA := hcount_side A πA φA hφA
  have hB := hcount_side B πB φB hφB
  have hEq : (Finset.univ.filter fun p : Γ => act p h = h).card *
      ((Finset.univ.image fun p : Γ => act p h).filter fun y =>
          C.evalGate A (φA y) = true).card =
    (Finset.univ.filter fun p : Γ => act p h = h).card *
      ((Finset.univ.image fun p : Γ => act p h).filter fun y =>
          C.evalGate B (φB y) = true).card := by
    rw [hA, hB]
    congr 2
    convert htuple_eq
  exact Nat.eq_of_mul_eq_mul_left hstab_pos hEq

/-- Lifting gate evaluation invariance across two `G`-extensions agreeing on `S_h \ S_g`. -/
private theorem evalGate_eq_of_agree_on_sdiff {L : Language.{u, v}} {n t : ℕ}
    (C : RelCircuit L n) (h : Fin C.size) {S_g S_h : Finset (Fin n)}
    (hSh_alt : C.IsAltSupport h S_h) (dEquiv : Fin t ≃ (S_h \ S_g : Finset (Fin n)))
    (M : L.Structure (Fin n)) {πM γ₁ γ₂ : Equiv.Perm (Fin n)}
    {φM ψ₁ ψ₂ : Equiv.Perm (Fin C.size)}
    (hγ₁ : γ₁ ∈ altFixingSubgroup S_g) (hγ₂ : γ₂ ∈ altFixingSubgroup S_g)
    (hagree : ∀ i, γ₁ (dEquiv i).val = γ₂ (dEquiv i).val)
    (hφM : C.IsAut πM φM) (hψ₁ : C.IsAut γ₁ ψ₁) (hψ₂ : C.IsAut γ₂ ψ₂) :
    C.evalGate M (φM (ψ₁ h)) = C.evalGate M (φM (ψ₂ h)) := by
  have hmem := inv_mul_mem_altFixingSubgroup_of_agree_on_sdiff dEquiv hγ₁ hγ₂ hagree
  obtain ⟨θ, hθ, hθ_fix⟩ := (C.mem_autGateStabilizer_iff h _).mp (hSh_alt hmem)
  have hmul : C.IsAut γ₂ (ψ₁ * θ) := by
    have := hψ₁.mul hθ
    rwa [show γ₁ * (γ₁⁻¹ * γ₂) = γ₂ by group] at this
  have h1 := (hφM.mul hmul).evalGate_eq_of_same_perm (hφM.mul hψ₂) M h
  simpa [Equiv.Perm.mul_apply, hθ_fix] using h1

/-- Conjugating a `t`-pebble bijective-game response `Φ` by permutations `πA, πB`. -/
private def pebbleTupleEquiv {n t : ℕ} (πA πB : Equiv.Perm (Fin n))
    (Φ : (Fin t → Fin n) ≃ (Fin t → Fin n)) : (Fin t → Fin n) ≃ (Fin t → Fin n) where
  toFun z i := πB⁻¹ (Φ (fun m => πA (z m)) i)
  invFun z' i := πA⁻¹ (Φ.symm (fun m => πB (z' m)) i)
  left_inv z := funext fun i => by
    have hcomp : (fun m => πB (πB⁻¹ (Φ (fun r => πA (z r)) m))) = Φ (fun r => πA (z r)) :=
      funext fun m => by rw [Equiv.Perm.inv_def, πB.apply_symm_apply]
    dsimp only
    rw [hcomp, Φ.symm_apply_apply, Equiv.Perm.inv_def, πA.symm_apply_apply]
  right_inv z' := funext fun i => by
    have hcomp : (fun m => πA (πA⁻¹ (Φ.symm (fun r => πB (z' r)) m))) =
        Φ.symm (fun r => πB (z' r)) :=
      funext fun m => by rw [Equiv.Perm.inv_def, πA.apply_symm_apply]
    dsimp only
    rw [hcomp, Φ.apply_symm_apply, Equiv.Perm.inv_def, πB.symm_apply_apply]

/-- Finding `t` unused pebbles disjoint from an existing embedding `ι : Fin a ↪ Fin w`. -/
private theorem exists_disjoint_pebble_injection {a t w : ℕ} (ι : Fin a ↪ Fin w) (h : a + t ≤ w) :
    ∃ j : Fin t → Fin w, Function.Injective j ∧ ∀ i : Fin t, j i ∉ Set.range ι := by
  let freePebbles : Finset (Fin w) := Finset.univ \ (Finset.univ.image ι)
  have hfree_card : t ≤ freePebbles.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
    omega
  let freeEquiv : Fin freePebbles.card ≃ freePebbles :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe freePebbles)).symm
  refine ⟨fun i => (freeEquiv ⟨i.val, lt_of_lt_of_le i.isLt hfree_card⟩).val,
    fun _ _ hEq => Fin.ext (by
      have := congrArg Fin.val (freeEquiv.injective (Subtype.ext hEq))
      exact this),
    fun i ⟨p, hp⟩ => (Finset.mem_sdiff.mp (freeEquiv _).property).2
      (hp ▸ Finset.mem_image_of_mem ι (Finset.mem_univ p))⟩

/-- Inductive gate-level invariance: if every gate of `C` has an `Alt`-support of size `≤ k`
(with `2 * k + 3 ≤ n`), `2 * k ≤ w`, `φA` extends `πA`, `φB` extends `πB`, and a winning position
of the infinite `w`-pebble bijective game on `(A, B)` matches `πA ∘ e` with `πB ∘ e` on an
`Alt`-support `S_g` of `g` of size `≤ k`, then `C.evalGate A (φA g) = C.evalGate B (φB g)`. -/
theorem evalGate_eq_of_bijPebbleWinsForever {L : Language.{u, v}} {n k w : ℕ}
    (C : RelCircuit L n)
    (hsupp : ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.IsAltSupport g S)
    (hn : 2 * k + 3 ≤ n) (hw : 2 * k ≤ w)
    (A B : L.Structure (Fin n)) :
    ∀ (d : ℕ) (g : Fin C.size), C.depth g ≤ d →
      ∀ (S_g : Finset (Fin n)), S_g.card ≤ k → C.IsAltSupport g S_g →
        ∀ (e : Fin S_g.card ≃ S_g) (πA πB : Equiv.Perm (Fin n))
          (φA φB : Equiv.Perm (Fin C.size)),
          C.IsAut πA φA → C.IsAut πB φB →
          ∀ (ι : Fin S_g.card ↪ Fin w) (S_peb : Set (Fin w))
            (a b : Fin w → Fin n),
            (∀ i, ι i ∈ S_peb) →
            (∀ i, a (ι i) = πA (e i).val) →
            (∀ i, b (ι i) = πB (e i).val) →
            @BijPebbleWinsForever L (Fin n) (Fin n) A B w S_peb a b →
            C.evalGate A (φA g) = C.evalGate B (φB g) := by
  classical
  intro d
  induction d with
  | zero =>
    intro g hdepth S_g hSg_card hSg_alt e πA πB φA φB hφA hφB ι S_peb a b hι_mem ha_eq hb_eq hwin
    have hchildren_empty : C.children g = ∅ := by
      by_contra hne
      obtain ⟨h, hh⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hlt := C.depth_lt_of_mem_children hh
      omega
    have hcount_eq : C.trueChildrenCount A (φA g) = C.trueChildrenCount B (φB g) := by
      rw [hφA.trueChildrenCount_eq, hφB.trueChildrenCount_eq, hchildren_empty]
      simp
    exact evalGate_eq_of_trueChildrenCount_eq C A B hSg_alt (by omega) e hφA hφB ι S_peb a b
      hι_mem ha_eq hb_eq (@bijPebbleWinsForever_partialIsoOn L (Fin n) (Fin n) A B w S_peb a b hwin)
      hcount_eq
  | succ d ih =>
    intro g hdepth S_g hSg_card hSg_alt e πA πB φA φB hφA hφB ι S_peb a b hι_mem ha_eq hb_eq hwin
    have hwin_sub : @BijPebbleWinsForever L (Fin n) (Fin n) A B w (Set.range ι) a b :=
      @bijPebbleWinsForever_of_subset L (Fin n) (Fin n) A B w _ _ a b
        (by rintro _ ⟨i, rfl⟩; exact hι_mem i) hwin
    have hcount_eq : C.trueChildrenCount A (φA g) = C.trueChildrenCount B (φB g) := by
      rw [hφA.trueChildrenCount_eq, hφB.trueChildrenCount_eq]
      refine card_filter_children_eq_of_orbit_eq C g S_g _ _ fun h hh => ?_
      obtain ⟨S_h, hSh_card, hSh_alt⟩ := hsupp h
      let D : Finset (Fin n) := S_h \ S_g
      have hD_card : D.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hSh_card
      have hn_SD : S_g.card + D.card + 2 ≤ n := by omega
      set t := D.card
      let dEquiv : Fin t ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
      obtain ⟨j, hj_inj, hj_not_range⟩ :=
        exists_disjoint_pebble_injection ι (by omega : S_g.card + t ≤ w)
      obtain ⟨Φ, hΦ⟩ := @bijPebbleWinsForever_multi L (Fin n) (Fin n) A B w t _ a b j hwin_sub
      let Φ₀ := pebbleTupleEquiv πA πB Φ
      have hΦ₀_valid := pebbleTupleEquiv_valid e πA πB ι j hj_inj hj_not_range a b ha_eq hb_eq Φ hΦ
      refine card_filter_orbit_eq_of_tuple_card_eq C g h hSg_alt hSh_alt hn_SD dEquiv A B
        πA πB φA φB hφA hφB ?_
      dsimp only
      have hΦ₀_Q (z : Fin t → Fin n) (hz_inj : Function.Injective z) (hz_disj : ∀ i, z i ∉ S_g) :
          (∃ γ ∈ altFixingSubgroup S_g, (∀ i, γ (dEquiv i).val = z i) ∧
            ∃ ψ, C.IsAut γ ψ ∧ C.evalGate A (φA (ψ h)) = true) ↔
          (∃ γ ∈ altFixingSubgroup S_g, (∀ i, γ (dEquiv i).val = Φ₀ z i) ∧
            ∃ ψ, C.IsAut γ ψ ∧ C.evalGate B (φB (ψ h)) = true) := by
        have hvalid' := (hΦ₀_valid z).mp ⟨hz_inj, hz_disj⟩
        obtain ⟨γA, hγA_G, hγA_map⟩ :=
          exists_altFixingSubgroup_extending Finset.disjoint_sdiff hn_SD dEquiv hz_inj hz_disj
        obtain ⟨γB, hγB_G, hγB_map⟩ :=
          exists_altFixingSubgroup_extending Finset.disjoint_sdiff hn_SD dEquiv hvalid'.1 hvalid'.2
        obtain ⟨ψA, hψA, _⟩ := (C.mem_autGateStabilizer_iff g _).mp (hSg_alt hγA_G)
        obtain ⟨ψB, hψB, _⟩ := (C.mem_autGateStabilizer_iff g _).mp (hSg_alt hγB_G)
        let e_h : Fin S_h.card ≃ S_h := (Fintype.equivFinOfCardEq (Fintype.card_coe S_h)).symm
        let ι_h := childPebbleEmb e dEquiv e_h ι j hj_inj hj_not_range
        have hΦ_eq : ∀ i, Φ (fun m => πA (z m)) i = πB (Φ₀ z i) := fun i => by
          simp only [Φ₀, pebbleTupleEquiv, Equiv.coe_fn_mk, Equiv.Perm.inv_def, πB.apply_symm_apply]
        have heval_eq : C.evalGate A ((φA * ψA) h) = C.evalGate B ((φB * ψB) h) :=
          ih h (Nat.lt_succ_iff.mp (lt_of_lt_of_le (C.depth_lt_of_mem_children hh) hdepth))
            S_h hSh_card hSh_alt e_h (πA * γA) (πB * γB) (φA * ψA) (φB * ψB)
            (hφA.mul hψA) (hφB.mul hψB) ι_h (Set.range ι ∪ Set.range j)
            (updateMany a j fun m => πA (z m)) (updateMany b j (Φ fun m => πA (z m)))
            (fun r => by
              rw [childPebbleEmb_apply]
              by_cases hr : (e_h r).val ∈ S_g <;> simp [hr])
            (fun r => updateMany_pebble_align e dEquiv e_h ι j hj_inj hj_not_range a πA γA
              (fun m => πA (z m)) z ha_eq (fun _ => rfl) hγA_G hγA_map r)
            (fun r => updateMany_pebble_align e dEquiv e_h ι j hj_inj hj_not_range b πB γB
              (Φ fun m => πA (z m)) (Φ₀ z) hb_eq hΦ_eq hγB_G hγB_map r)
            (hΦ fun m => πA (z m))
        exact ⟨fun ⟨γ, hγG, hγm, ψ, hψ, hA⟩ => ⟨γB, hγB_G, hγB_map, ψB, hψB,
            heval_eq.symm.trans ((evalGate_eq_of_agree_on_sdiff C h hSh_alt dEquiv A hγG hγA_G
              (fun i => (hγm i).trans (hγA_map i).symm) hφA hψ hψA).symm.trans hA)⟩,
          fun ⟨γ, hγG, hγm, ψ, hψ, hB⟩ => ⟨γA, hγA_G, hγA_map, ψA, hψA,
            heval_eq.trans ((evalGate_eq_of_agree_on_sdiff C h hSh_alt dEquiv B hγG hγB_G
              (fun i => (hγm i).trans (hγB_map i).symm) hφB hψ hψB).symm.trans hB)⟩⟩
      refine Finset.card_bij (fun z _ => Φ₀ z)
        (fun z hz => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have hv := (hΦ₀_valid z).mp ⟨hz.1, hz.2.1⟩
          exact ⟨hv.1, hv.2, (hΦ₀_Q z hz.1 hz.2.1).mp hz.2.2⟩)
        (fun _ _ _ _ hEq => Φ₀.injective hEq)
        (fun z' hz' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
          have hv : Function.Injective (Φ₀.symm z') ∧ ∀ i, Φ₀.symm z' i ∉ S_g :=
            (hΦ₀_valid (Φ₀.symm z')).mpr (by
              change Function.Injective (Φ₀ (Φ₀.symm z')) ∧ ∀ i, Φ₀ (Φ₀.symm z') i ∉ S_g
              rw [Φ₀.apply_symm_apply]
              exact ⟨hz'.1, hz'.2.1⟩)
          refine ⟨Φ₀.symm z', ?_, Φ₀.apply_symm_apply z'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv.1, hv.2, (hΦ₀_Q (Φ₀.symm z') hv.1 hv.2).mpr (by simpa using hz'.2.2)⟩)
    exact evalGate_eq_of_trueChildrenCount_eq C A B hSg_alt (by omega) e hφA hφB ι S_peb a b
      hι_mem ha_eq hb_eq (@bijPebbleWinsForever_partialIsoOn L (Fin n) (Fin n) A B w S_peb a b hwin)
      hcount_eq

/-- **Counting-game invariance for symmetric threshold circuits** (after [AndersonDawar2017];
[Hella1996]): if `C` is symmetric
(`C.IsSymmetric`), every gate of `C` has an `Alt`-support of size at most `k` (with
`2 * k + 3 ≤ n`), and Duplicator wins the infinite `w`-pebble bijective game on `(A, B)` from `∅`
(`2 * k ≤ w`), then `C.eval A = C.eval B`. -/
theorem eval_eq_of_bijPebbleWinsForever {L : Language.{u, v}} {n k w : ℕ}
    (C : RelCircuit L n) (hSym : C.IsSymmetric)
    (hsupp : ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.IsAltSupport g S)
    (hn : 2 * k + 3 ≤ n) (hw : 2 * k ≤ w)
    (A B : L.Structure (Fin n)) (a₀ b₀ : Fin w → Fin n)
    (hwin : @BijPebbleWinsForever L (Fin n) (Fin n) A B w ∅ a₀ b₀) :
    C.eval A = C.eval B := by
  rw [RelCircuit.eval_eq, RelCircuit.eval_eq]
  let e0 : Fin (∅ : Finset (Fin n)).card ≃ (∅ : Finset (Fin n)) :=
    { toFun := fun i => Fin.elim0 (Fin.cast Finset.card_empty i)
      invFun := fun x => False.elim (Finset.notMem_empty x.val x.property)
      left_inv := fun i => Fin.elim0 (Fin.cast Finset.card_empty i)
      right_inv := fun x => False.elim (Finset.notMem_empty x.val x.property) }
  let ι0 : Fin (∅ : Finset (Fin n)).card ↪ Fin w :=
    ⟨fun i => Fin.elim0 (Fin.cast Finset.card_empty i),
      fun i => Fin.elim0 (Fin.cast Finset.card_empty i)⟩
  have hout := evalGate_eq_of_bijPebbleWinsForever C hsupp hn hw A B
    (C.depth C.out) C.out le_rfl ∅ (by simp) (C.isAltSupport_out_empty hSym) e0 1 1 1 1
    C.isAut_one C.isAut_one ι0 ∅ a₀ b₀
    (fun i => Fin.elim0 (Fin.cast Finset.card_empty i))
    (fun i => Fin.elim0 (Fin.cast Finset.card_empty i))
    (fun i => Fin.elim0 (Fin.cast Finset.card_empty i)) hwin
  simpa using hout

/-- **Combined support + counting invariance theorem**: if `13 * (k + 1) ≤ n`,
`2 * k ≤ w`, `C` is a symmetric threshold circuit (`C.IsSymmetric`) on `n` vertices of size
`C.size < Nat.choose n (k + 1)`, and Duplicator wins the infinite `w`-pebble bijective game on
`(A, B)` from `∅`, then `C.eval A = C.eval B`. -/
theorem eval_eq_of_size_lt_choose {L : Language.{u, v}} {n k w : ℕ}
    (C : RelCircuit L n) (hSym : C.IsSymmetric)
    (hk : 13 * (k + 1) ≤ n) (hw : 2 * k ≤ w)
    (hsize : C.size < Nat.choose n (k + 1))
    (A B : L.Structure (Fin n)) (a₀ b₀ : Fin w → Fin n)
    (hwin : @BijPebbleWinsForever L (Fin n) (Fin n) A B w ∅ a₀ b₀) :
    C.eval A = C.eval B := by
  have hsupp : ∀ g : Fin C.size, ∃ S : Finset (Fin n), S.card ≤ k ∧ C.IsAltSupport g S := by
    intro g
    have hidx : (C.autGateStabilizer g).index < Nat.choose n (k + 1) :=
      lt_of_le_of_lt (C.autGateStabilizer_index_le_size hSym g) hsize
    obtain ⟨S, hScard, hSalt⟩ :=
      exists_altSupport_of_index_lt_choose hk (C.autGateStabilizer g) hidx
    exact ⟨S, Nat.lt_succ_iff.mp hScard, hSalt⟩
  exact eval_eq_of_bijPebbleWinsForever C hSym hsupp (by omega) hw A B a₀ b₀ hwin

end MainTheorem

end Cslib.Circuits.Boolean.SymmetricCircuit
