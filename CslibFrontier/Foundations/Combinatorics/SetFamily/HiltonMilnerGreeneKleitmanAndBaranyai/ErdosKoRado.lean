/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Erdős–Ko–Rado Theorem and Coordinate Splitting

Katona's (1972) cyclic-permutation proof of the Erdős–Ko–Rado (1961) theorem, together with the
coordinate-splitting operators `splitZero` and `splitOne` on `Fin (m + 1)` used in the inductive
proofs of the Hilton–Milner, Frankl–Tokushige, Katona, and Baranyai theorems.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.erdos_ko_rado_card_le`: every `1`-intersecting
  `k`-uniform family on `Fin n` with `1 ≤ k` and `2 * k ≤ n` has size at most
  `(n - 1).choose (k - 1)`.
* `Cslib.Combinatorics.ExtremalSetFamily.Splitting.card_splitZero_add_splitOne`,
  `splitOne_isTIntersecting_of_shifted`, `splitOne_cross_of_shifted`: coordinate-splitting
  invariants for left-shifted intersecting and cross-intersecting families.

## Implementation notes

In Katona's circle proof, the per-permutation bound (`card_permArc_mem_le`) pairs each cyclic offset
`t ∈ {1, …, k - 1}` with its opposite offset `n - k + t` so at most one arc in each pair lies in
`ℱ`, while the fiber count (`card_perm_arc_eq`) exhibits an explicit equivalence between
permutations sending an arc to `A` and pairs of bijections on `A` and `Aᶜ`.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open scoped BigOperators

section ErdosKoRadoHelpers

/-- Cyclic `k`-arc starting at `r : Fin n`. -/
private def baseArc {n : ℕ} (k : ℕ) (hn : 0 < n) (r : Fin n) : Finset (Fin n) :=
  (Finset.range k).image fun t => ⟨(r.val + t) % n, Nat.mod_lt _ hn⟩

/-- Image of `baseArc k hn r` under a permutation `σ : Equiv.Perm (Fin n)`. -/
private def permArc {n : ℕ} (k : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    Finset (Fin n) :=
  (Finset.range k).image fun t => σ ⟨(r.val + t) % n, Nat.mod_lt _ hn⟩

private lemma card_baseArc {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (r : Fin n) :
    (baseArc k hn r).card = k := by
  refine (Finset.card_image_of_injOn fun t₁ h₁ t₂ h₂ h => ?_).trans (Finset.card_range k)
  have ht1 := Finset.mem_range.mp h₁
  have ht2 := Finset.mem_range.mp h₂
  have hmod : (r.val + t₁) % n = (r.val + t₂) % n := congrArg Fin.val h
  have hr := r.isLt
  have hmod_lt : ∀ x, x < 2 * n → x % n = if x < n then x else x - n := fun x hx => by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod_lt _ (by omega), hmod_lt _ (by omega)] at hmod
  split_ifs at hmod <;> omega

/-- In a cyclic ordering `σ`, at most `k` arcs of length `k` lie in a `1`-intersecting family
(Katona's circle lemma). -/
private lemma card_permArc_mem_le {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hn_pos : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hinter : IsTIntersecting 1 ℱ) (σ : Equiv.Perm (Fin n)) :
    (univ.filter fun r : Fin n => permArc k hn_pos σ r ∈ ℱ).card ≤ k := by
  let S := univ.filter fun r : Fin n => permArc k hn_pos σ r ∈ ℱ
  by_cases hemp : S = ∅
  · change S.card ≤ k
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le k
  · obtain ⟨r₀, hr₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    have hr₀_mem : permArc k hn_pos σ r₀ ∈ ℱ := (Finset.mem_filter.mp hr₀).right
    -- Phase 1: Opposite offset arcs at `r₀ + t` and `r₀ + n - k + t` are disjoint.
    have hdisj_pair : ∀ t : ℕ, 1 ≤ t → t < k →
        Disjoint (baseArc k hn_pos ⟨(r₀.val + t) % n, Nat.mod_lt _ hn_pos⟩)
          (baseArc k hn_pos ⟨(r₀.val + n - k + t) % n, Nat.mod_lt _ hn_pos⟩) := by
      intro t ht1 htk
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hx₂
      have h1 := Finset.mem_range.mp hu₁
      have h2 := Finset.mem_range.mp hu₂
      have hval : ((r₀.val + n - k + t) % n + u₂) % n = ((r₀.val + t) % n + u₁) % n :=
        congrArg Fin.val hEq
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hval
      have hsub : (r₀.val + t + (n - k + u₂)) % n = (r₀.val + t + u₁) % n := by
        have hrearr : r₀.val + n - k + t + u₂ = r₀.val + t + (n - k + u₂) := by omega
        rwa [← hrearr]
      have hmod_eq : (n - k + u₂) % n = u₁ % n := by
        have h1' := congrArg (fun a => (a + (n - (r₀.val + t) % n)) % n) hsub
        have hcancel : ∀ m : ℕ, ((r₀.val + t + m) % n + (n - (r₀.val + t) % n)) % n = m % n := by
          intro m
          rw [Nat.mod_add_mod]
          have hle : (r₀.val + t) % n < n := Nat.mod_lt _ hn_pos
          have h1'' : r₀.val + t + m + (n - (r₀.val + t) % n) =
              ((r₀.val + t) / n + 1) * n + m := by
            have hdiv := Nat.div_add_mod (r₀.val + t) n
            have hmul : ((r₀.val + t) / n + 1) * n = n * ((r₀.val + t) / n) + n := by ring
            omega
          rw [h1'', Nat.mul_add_mod_self_right]
        rwa [hcancel, hcancel] at h1'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
      omega
    -- Phase 2: Every `r ∈ S` lies at cyclic offset `< k` or `> n - k` from `r₀`.
    have hoff : ∀ r ∈ S,
        let d := (r.val + n - r₀.val) % n
        d < k ∨ n - k < d := by
      intro r hr d
      have hr_mem : permArc k hn_pos σ r ∈ ℱ := (Finset.mem_filter.mp hr).right
      have hcard_pos : 0 < (permArc k hn_pos σ r₀ ∩ permArc k hn_pos σ r).card :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (hinter _ hr₀_mem _ hr_mem)
      have hinter1 : (permArc k hn_pos σ r₀ ∩ permArc k hn_pos σ r).Nonempty :=
        Finset.card_pos.mp hcard_pos
      obtain ⟨y, hy⟩ := hinter1
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hy2
      have h1 := Finset.mem_range.mp hu₁
      have h2 := Finset.mem_range.mp hu₂
      have hval : (r.val + u₂) % n = (r₀.val + u₁) % n := congrArg Fin.val (σ.injective hEq)
      have hd_add : (d + u₂) % n = u₁ % n := by
        have hr_lt := r.isLt
        have hr0_lt := r₀.isLt
        have h1' : (d + u₂) % n = ((r.val + u₂) + (n - r₀.val)) % n := by
          dsimp only [d]
          rw [Nat.mod_add_mod]
          congr 1
          omega
        rw [h1', ← Nat.mod_add_mod, hval, Nat.mod_add_mod]
        have h2' : r₀.val + u₁ + (n - r₀.val) = n + u₁ := by omega
        rw [h2', Nat.add_mod_left]
      have hd_lt : d < n := Nat.mod_lt _ hn_pos
      have hu1_lt : u₁ < n := by omega
      rw [Nat.mod_eq_of_lt hu1_lt] at hd_add
      by_cases hsum : d + u₂ < n
      · rw [Nat.mod_eq_of_lt hsum] at hd_add
        left
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hd_add
        right
        omega
    -- Phase 3: Inject `S` into `Fin k` by folding opposite offset pairs into the same bucket.
    let bucket (r : Fin n) : Fin k :=
      let d := (r.val + n - r₀.val) % n
      if h1 : d < k then ⟨d, h1⟩
      else if h2 : n - k < d then
        ⟨d + k - n, Nat.sub_lt_left_of_lt_add (by omega)
          (Nat.add_lt_add_right (Nat.mod_lt (r.val + n - r₀.val) hn_pos) k)⟩
      else ⟨0, hk⟩
    have hinj : Set.InjOn bucket S := by
      have hreq : ∀ r : Fin n, r.val = (r₀.val + (r.val + n - r₀.val) % n) % n := fun r => by
        have hr := r.isLt
        have hr0 := r₀.isLt
        have hadd : r₀.val + (r.val + n - r₀.val) = n + r.val := by omega
        rw [Nat.add_mod_mod, hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
      have hcross : ∀ {r₁ r₂ : Fin n}, r₁ ∈ S → r₂ ∈ S →
          let d₁ := (r₁.val + n - r₀.val) % n
          let d₂ := (r₂.val + n - r₀.val) % n
          d₁ < k → n - k < d₂ → d₁ = d₂ + k - n → False := by
        intro r₁ r₂ h₁ h₂ d₁ d₂ hlt1 hgt2 hb
        have hd2_lt : d₂ < n := Nat.mod_lt _ hn_pos
        have hdisj := hdisj_pair d₁ (by omega) hlt1
        have hr1_eq : r₁ = ⟨(r₀.val + d₁) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext (hreq r₁)
        have hadd2 : r₀.val + n - k + d₁ = r₀.val + d₂ := by omega
        have hr2_eq : r₂ = ⟨(r₀.val + n - k + d₁) % n, Nat.mod_lt _ hn_pos⟩ :=
          Fin.ext ((hreq r₂).trans (by rw [hadd2]))
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
          have h := hinter _ (Finset.mem_filter.mp h₁).right _ (Finset.mem_filter.mp h₂).right
          omega : 0 < (permArc k hn_pos σ r₁ ∩ permArc k hn_pos σ r₂).card)
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        obtain ⟨u₁, hu₁, hE1⟩ := Finset.mem_image.mp hy1
        obtain ⟨u₂, hu₂, hE2⟩ := Finset.mem_image.mp hy2
        have hx_in1 : σ.symm y ∈ baseArc k hn_pos r₁ :=
          Finset.mem_image.mpr ⟨u₁, hu₁, σ.injective (by rw [σ.apply_symm_apply, hE1])⟩
        have hx_in2 : σ.symm y ∈ baseArc k hn_pos r₂ :=
          Finset.mem_image.mpr ⟨u₂, hu₂, σ.injective (by rw [σ.apply_symm_apply, hE2])⟩
        exact Finset.disjoint_left.mp hdisj (hr1_eq ▸ hx_in1) (hr2_eq ▸ hx_in2)
      intro r₁ h₁ r₂ h₂ hbeq
      have ho1 := hoff r₁ h₁
      have ho2 := hoff r₂ h₂
      set d₁ := (r₁.val + n - r₀.val) % n
      set d₂ := (r₂.val + n - r₀.val) % n
      have hd1_lt : d₁ < n := Nat.mod_lt _ hn_pos
      have hd2_lt : d₂ < n := Nat.mod_lt _ hn_pos
      have heq_of_d : d₁ = d₂ → r₁ = r₂ := fun hd => Fin.ext <| by
        rw [hreq r₁, hreq r₂]
        change (r₀.val + d₁) % n = (r₀.val + d₂) % n
        rw [hd]
      by_cases hlt1 : d₁ < k <;> by_cases hlt2 : d₂ < k
      · exact heq_of_d (by simpa [bucket, d₁, d₂, hlt1, hlt2] using congrArg Fin.val hbeq)
      · have hgt2 : n - k < d₂ := ho2.resolve_left hlt2
        exact (hcross h₁ h₂ hlt1 hgt2
          (by simpa [bucket, d₁, d₂, hlt1, hlt2, hgt2] using congrArg Fin.val hbeq)).elim
      · have hgt1 : n - k < d₁ := ho1.resolve_left hlt1
        exact (hcross h₂ h₁ hlt2 hgt1
          (by simpa [bucket, d₁, d₂, hlt1, hlt2, hgt1] using (congrArg Fin.val hbeq).symm)).elim
      · have hgt1 : n - k < d₁ := ho1.resolve_left hlt1
        have hgt2 : n - k < d₂ := ho2.resolve_left hlt2
        have hb : d₁ + k - n = d₂ + k - n := by
          simpa [bucket, d₁, d₂, hlt1, hlt2, hgt1, hgt2] using congrArg Fin.val hbeq
        exact heq_of_d (by omega)
    calc S.card ≤ (univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn bucket (fun _ _ => Finset.mem_univ _) hinj
      _ = k := Finset.card_fin k

/-- For a fixed `k`-subset `A` of `Fin n` and fixed starting position `r`, exactly
`k! * (n - k)!` permutations send `baseArc k hn_pos r` onto `A`. -/
private lemma card_perm_arc_eq {n k : ℕ} (hn_pos : 0 < n) (hkn : k ≤ n)
    {A : Finset (Fin n)} (hAk : A.card = k) (r : Fin n) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => permArc k hn_pos σ r = A).card =
      k.factorial * (n - k).factorial := by
  have hIcard : (baseArc k hn_pos r).card = k := card_baseArc hn_pos hkn r
  have hIc_card : (univ \ baseArc k hn_pos r).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
  have hAc_card : (univ \ A).card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAk]
  have hchar : ∀ σ : Equiv.Perm (Fin n),
      permArc k hn_pos σ r = A ↔ ∀ x : Fin n, x ∈ baseArc k hn_pos r ↔ σ x ∈ A := by
    intro σ
    have himg : permArc k hn_pos σ r = (baseArc k hn_pos r).image σ := by
      ext y
      simp [permArc, baseArc]
    rw [himg]
    constructor
    · intro h x
      rw [← h]
      refine ⟨fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩, fun hx => ?_⟩
      obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp hx
      exact σ.injective hyEq ▸ hy
    · intro h
      ext y
      rw [Finset.mem_image]
      exact ⟨fun ⟨x, hx, hxEq⟩ => hxEq ▸ (h x).mp hx,
        fun hy => ⟨σ.symm y, (h (σ.symm y)).mpr (by simpa using hy), σ.apply_symm_apply y⟩⟩
  let T1 := {x : Fin n // x ∈ baseArc k hn_pos r} ≃ {y : Fin n // y ∈ A}
  let T2 := {x : Fin n // x ∈ univ \ baseArc k hn_pos r} ≃ {y : Fin n // y ∈ univ \ A}
  let ePerm : {σ : Equiv.Perm (Fin n) // permArc k hn_pos σ r = A} ≃ T1 × T2 :=
    { toFun := fun ⟨σ, hσ⟩ =>
        (⟨fun x => ⟨σ x.val, ((hchar σ).mp hσ x.val).mp x.property⟩,
          fun y => ⟨σ.symm y.val, ((hchar σ).mp hσ (σ.symm y.val)).mpr (by simp [y.property])⟩,
          fun x => Subtype.ext (σ.symm_apply_apply x.val),
          fun y => Subtype.ext (σ.apply_symm_apply y.val)⟩,
         ⟨fun x => ⟨σ x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_sdiff.mp x.property).right (((hchar σ).mp hσ x.val).mpr h)⟩⟩,
          fun y => ⟨σ.symm y.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_sdiff.mp y.property).right
              (by simpa using ((hchar σ).mp hσ (σ.symm y.val)).mp h)⟩⟩,
          fun x => Subtype.ext (σ.symm_apply_apply x.val),
          fun y => Subtype.ext (σ.apply_symm_apply y.val)⟩)
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨⟨fun x => if hx : x ∈ baseArc k hn_pos r then (e₁ ⟨x, hx⟩).val
            else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val,
          fun y => if hy : y ∈ A then (e₁.symm ⟨y, hy⟩).val
            else (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val,
          fun x => by
            by_cases hx : x ∈ baseArc k hn_pos r
            · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).property, e₁.symm_apply_apply]
            · have hnot : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ A :=
                (Finset.mem_sdiff.mp (e₂ ⟨x, _⟩).property).right
              simp only [hx, hnot, ↓reduceDIte, e₂.symm_apply_apply],
          fun y => by
            by_cases hy : y ∈ A
            · simp only [hy, ↓reduceDIte, (e₁.symm ⟨y, hy⟩).property, e₁.apply_symm_apply]
            · have hnot : (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).val ∉
                  baseArc k hn_pos r := (Finset.mem_sdiff.mp (e₂.symm ⟨y, _⟩).property).right
              simp only [hy, hnot, ↓reduceDIte, e₂.apply_symm_apply]⟩,
         (hchar _).mpr fun x => by
           change x ∈ baseArc k hn_pos r ↔
             (if hx : x ∈ baseArc k hn_pos r then (e₁ ⟨x, hx⟩).val
               else (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val) ∈ A
           by_cases hx : x ∈ baseArc k hn_pos r
           · simp only [hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).property]
           · have hnot : (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val ∉ A :=
               (Finset.mem_sdiff.mp (e₂ ⟨x, _⟩).property).right
             simp only [hx, hnot, ↓reduceDIte]⟩
      left_inv := fun ⟨σ, _⟩ => Subtype.ext (Equiv.ext fun x => by
        change (if hx : x ∈ baseArc k hn_pos r then σ x else σ x) = σ x
        split_ifs <;> rfl)
      right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
        (Equiv.ext fun x => Subtype.ext (by
          change (if hx : x.val ∈ baseArc k hn_pos r then (e₁ ⟨x.val, hx⟩).val
            else (e₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val) = (e₁ x).val
          simp only [x.property, ↓reduceDIte]))
        (Equiv.ext fun x => Subtype.ext (by
          change (if hx : x.val ∈ baseArc k hn_pos r then (e₁ ⟨x.val, hx⟩).val
            else (e₂ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).val) = (e₂ x).val
          have hnot : x.val ∉ baseArc k hn_pos r := (Finset.mem_sdiff.mp x.property).right
          simp only [hnot, ↓reduceDIte])) }
  have hcard_equiv : ∀ (S₁ S₂ : Finset (Fin n)) (m : ℕ), S₁.card = m → S₂.card = m →
      Fintype.card ({x : Fin n // x ∈ S₁} ≃ {y : Fin n // y ∈ S₂}) = m.factorial :=
    fun S₁ S₂ m h1 h2 => by
      rw [Fintype.card_congr (Equiv.equivCongr
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h1]))
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h2]))),
        Fintype.card_perm, Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr ePerm, Fintype.card_prod,
    hcard_equiv _ _ k hIcard hAk, hcard_equiv _ _ (n - k) hIc_card hAc_card]

end ErdosKoRadoHelpers

/-- **Erdős–Ko–Rado Theorem (1961; Katona 1972 circle proof):** every `1`-intersecting `k`-uniform
family on `Fin n` with `1 ≤ k` and `2 * k ≤ n` has size at most `(n - 1).choose (k - 1)`. -/
theorem erdos_ko_rado_card_le {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hunif : ℱ ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting 1 ℱ) :
    ℱ.card ≤ (n - 1).choose (k - 1) := by
  have hn_pos : 0 < n := by omega
  -- Double-count `P := {(σ, r) : Perm (Fin n) × Fin n | permArc k hn_pos σ r ∈ ℱ}`.
  set P := univ.filter fun p : Equiv.Perm (Fin n) × Fin n => permArc k hn_pos p.fst p.snd ∈ ℱ
  have hP_le : P.card ≤ n.factorial * k := by
    have hsplit : P.card = ∑ σ : Equiv.Perm (Fin n),
        (univ.filter fun r : Fin n => permArc k hn_pos σ r ∈ ℱ).card := by
      simp_rw [P, Finset.card_filter]
      exact Fintype.sum_prod_type _
    rw [hsplit]
    calc ∑ σ : Equiv.Perm (Fin n), (univ.filter fun r : Fin n => permArc k hn_pos σ r ∈ ℱ).card
        ≤ ∑ _σ : Equiv.Perm (Fin n), k :=
            Finset.sum_le_sum fun σ _ => card_permArc_mem_le hk hn hn_pos hinter σ
      _ = n.factorial * k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_id]
  have hP_eq : P.card = ℱ.card * (n * (k.factorial * (n - k).factorial)) := by
    have hfiber : P.card = ∑ A ∈ ℱ, (P.filter fun p => permArc k hn_pos p.fst p.snd = A).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_filter.mp hp).right)
    rw [hfiber]
    have hA_val : ∀ A ∈ ℱ, (P.filter fun p => permArc k hn_pos p.fst p.snd = A).card =
        n * (k.factorial * (n - k).factorial) := fun A hA => by
      have hfilt : P.filter (fun p => permArc k hn_pos p.fst p.snd = A) =
          univ.filter fun p : Equiv.Perm (Fin n) × Fin n => permArc k hn_pos p.fst p.snd = A := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.right, fun h => ⟨h.symm ▸ hA, h⟩⟩
      rw [hfilt]
      have hswap :
          (univ.filter fun p : Equiv.Perm (Fin n) × Fin n =>
            permArc k hn_pos p.fst p.snd = A).card =
            ∑ r : Fin n,
              (univ.filter fun σ : Equiv.Perm (Fin n) => permArc k hn_pos σ r = A).card := by
        simp_rw [Finset.card_filter]
        exact Fintype.sum_prod_type_right _
      rw [hswap]
      have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hA)).right
      calc ∑ r : Fin n, (univ.filter fun σ : Equiv.Perm (Fin n) => permArc k hn_pos σ r = A).card
          = ∑ _r : Fin n, k.factorial * (n - k).factorial :=
              Finset.sum_congr rfl fun r _ => card_perm_arc_eq hn_pos (by omega) hAk r
        _ = n * (k.factorial * (n - k).factorial) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [Finset.sum_congr rfl hA_val, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hmul : ℱ.card * (n * (k.factorial * (n - k).factorial)) ≤
      (n - 1).choose (k - 1) * (n * (k.factorial * (n - k).factorial)) := by
    rw [← hP_eq]
    refine hP_le.trans (le_of_eq ?_)
    have hn_fac : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hk_fac : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hch := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
    have hsub : n - 1 - (k - 1) = n - k := by omega
    rw [hsub] at hch
    rw [hn_fac, hk_fac]
    calc n * (n - 1).factorial * k
        = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) * k := by rw [← hch]
      _ = (n - 1).choose (k - 1) * (n * (k * (k - 1).factorial * (n - k).factorial)) := by ring
  have hpos : 0 < n * (k.factorial * (n - k).factorial) :=
    Nat.mul_pos hn_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
  exact Nat.le_of_mul_le_mul_right hmul hpos

namespace Splitting

open LeftShifting

/-- Computable restriction of a subset of `Fin (m + 1)` to `Fin m` via `Fin.castSucc`. -/
@[expose] def restrictCastSucc {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  univ.filter fun i : Fin m => i.castSucc ∈ A

/-- Subfamily `ℱ⁰` of sets avoiding `Fin.last m`, restricted to `Fin m`. -/
@[expose] def splitZero {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  (ℱ.filter fun A => Fin.last m ∉ A).image restrictCastSucc

/-- Subfamily `ℱ¹` of sets containing `Fin.last m`, with `Fin.last m` removed and restricted to
`Fin m`. -/
@[expose] def splitOne {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  (ℱ.filter fun A => Fin.last m ∈ A).image restrictCastSucc

private lemma restrictCastSucc_injOn_of_last_iff {m : ℕ} {p : Prop}
    {ℱ : Finset (Finset (Fin (m + 1)))} (hlast : ∀ A ∈ ℱ, (Fin.last m ∈ A) ↔ p) :
    Set.InjOn restrictCastSucc (ℱ : Set (Finset (Fin (m + 1)))) := by
  intro A hA B hB heq
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · exact (hlast A hA).trans (hlast B hB).symm
  · have h := Finset.ext_iff.mp heq i
    simpa [restrictCastSucc] using h

/-- Splitting at `Fin.last m` partitions the cardinality of `ℱ`. -/
lemma card_splitZero_add_splitOne {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) :
    (splitZero ℱ).card + (splitOne ℱ).card = ℱ.card := by
  have h0 : (splitZero ℱ).card = (ℱ.filter fun A => Fin.last m ∉ A).card :=
    Finset.card_image_of_injOn (restrictCastSucc_injOn_of_last_iff (p := False) fun A hA =>
      ⟨(Finset.mem_filter.mp hA).right, False.elim⟩)
  have h1 : (splitOne ℱ).card = (ℱ.filter fun A => Fin.last m ∈ A).card :=
    Finset.card_image_of_injOn (restrictCastSucc_injOn_of_last_iff (p := True) fun A hA =>
      ⟨fun _ => trivial, fun _ => (Finset.mem_filter.mp hA).right⟩)
  rw [h0, h1, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun A => Fin.last m ∈ A)

/-- Lifting `restrictCastSucc A` back by `Fin.castSuccEmb` recovers `A` when `Fin.last m ∉ A`. -/
lemma map_castSucc_preimage_of_notMem {m : ℕ} {A : Finset (Fin (m + 1))} (hnot : Fin.last m ∉ A) :
    (restrictCastSucc A).map (Fin.castSuccEmb (n := m)) = A := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [hnot, Fin.castSucc_ne_last]
  · simp [restrictCastSucc]

/-- Lifting `restrictCastSucc A` back by `Fin.castSuccEmb` and inserting `Fin.last m` recovers `A`
when `Fin.last m ∈ A`. -/
lemma insert_last_map_preimage_of_mem {m : ℕ} {A : Finset (Fin (m + 1))} (hmem : Fin.last m ∈ A) :
    insert (Fin.last m) ((restrictCastSucc A).map (Fin.castSuccEmb (n := m))) = A := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [hmem]
  · simp [restrictCastSucc, Fin.castSucc_ne_last]

/-- `splitZero` preserves `k`-uniformity. -/
lemma splitZero_subset_powersetCard {m k : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    (hunif : ℱ ⊆ univ.powersetCard k) :
    splitZero ℱ ⊆ univ.powersetCard k := by
  intro E hE
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hAℱ, hnot⟩ := Finset.mem_filter.mp hA
  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hAℱ)).right
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  have hmap := congrArg Finset.card (map_castSucc_preimage_of_notMem hnot)
  rw [Finset.card_map, hAk] at hmap
  exact hmap

/-- `splitOne` maps `k`-uniform families to `(k - 1)`-uniform families. -/
lemma splitOne_subset_powersetCard {m k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset (Fin (m + 1)))} (hunif : ℱ ⊆ univ.powersetCard k) :
    splitOne ℱ ⊆ univ.powersetCard (k - 1) := by
  intro E hE
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨hAℱ, hmem⟩ := Finset.mem_filter.mp hA
  have hAk : A.card = k := (Finset.mem_powersetCard.mp (hunif hAℱ)).right
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  have hmap := congrArg Finset.card (insert_last_map_preimage_of_mem hmem)
  have hnot_last : Fin.last m ∉ (restrictCastSucc A).map (Fin.castSuccEmb (n := m)) := by
    simp [Fin.castSucc_ne_last]
  rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, hAk] at hmap
  omega

/-- Membership characterization for `splitZero ℱ`. -/
lemma mem_splitZero_iff {m : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))} {E : Finset (Fin m)} :
    E ∈ splitZero ℱ ↔ E.map (Fin.castSuccEmb (n := m)) ∈ ℱ := by
  constructor
  · intro hE
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hAℱ, hnot⟩ := Finset.mem_filter.mp hA
    rwa [map_castSucc_preimage_of_notMem hnot]
  · intro hmem
    refine Finset.mem_image.mpr ⟨E.map (Fin.castSuccEmb (n := m)),
      Finset.mem_filter.mpr ⟨hmem, by simp [Fin.castSucc_ne_last]⟩, ?_⟩
    ext i
    simp [restrictCastSucc]

/-- Membership characterization for `splitOne ℱ`. -/
lemma mem_splitOne_iff {m : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))} {E : Finset (Fin m)} :
    E ∈ splitOne ℱ ↔ insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))) ∈ ℱ := by
  constructor
  · intro hE
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hAℱ, hmem⟩ := Finset.mem_filter.mp hA
    rwa [insert_last_map_preimage_of_mem hmem]
  · intro hmem
    refine Finset.mem_image.mpr ⟨insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))),
      Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self _ _⟩, ?_⟩
    ext i
    simp [restrictCastSucc, Fin.castSucc_ne_last]

/-- `splitZero` preserves the `t`-intersecting property. -/
lemma splitZero_isTIntersecting {m t : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    (hinter : IsTIntersecting t ℱ) : IsTIntersecting t (splitZero ℱ) := by
  intro E₁ h1 E₂ h2
  have hinter' := hinter _ (mem_splitZero_iff.mp h1) _ (mem_splitZero_iff.mp h2)
  have heq : E₁.map (Fin.castSuccEmb (n := m)) ∩ E₂.map (Fin.castSuccEmb (n := m)) =
      (E₁ ∩ E₂).map (Fin.castSuccEmb (n := m)) := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x <;> simp [Fin.castSucc_ne_last]
  rwa [heq, Finset.card_map] at hinter'

/-- Shifting `Fin.last m` down to an unused coordinate `u.castSucc` replaces `Fin.last m` by
`u.castSucc`. -/
private lemma shiftSet_insert_last {m : ℕ} {E : Finset (Fin m)} {u : Fin m} (hu : u ∉ E) :
    shiftSet u.castSucc (Fin.last m) (insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))) =
      insert u.castSucc (E.map (Fin.castSuccEmb (n := m))) := by
  have hcond : Fin.last m ∈ insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))) ∧
      u.castSucc ∉ insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m))) :=
    ⟨Finset.mem_insert_self _ _, by simp [Fin.castSucc_ne_last, hu]⟩
  dsimp only [shiftSet]
  rw [ite_eq_left hcond, Finset.erase_insert (by simp [Fin.castSucc_ne_last])]

/-- For a left-shifted `k`-uniform `t`-intersecting family with `2 * k - t ≤ m`, the upper section
`splitOne ℱ` remains `t`-intersecting. -/
lemma splitOne_isTIntersecting_of_shifted {m k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hm : 2 * k - t ≤ m) {ℱ : Finset (Finset (Fin (m + 1)))}
    (hunif : ℱ ⊆ univ.powersetCard k) (hinter : IsTIntersecting t ℱ)
    (hsh : ∀ i j : Fin (m + 1), i < j → ∀ A ∈ ℱ, shiftSet i j A ∈ ℱ) :
    IsTIntersecting t (splitOne ℱ) := by
  intro E₁ h1 E₂ h2
  have h1' := mem_splitOne_iff.mp h1
  have h2' := mem_splitOne_iff.mp h2
  have hE1k : E₁.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hunif h1)).right
  have hE2k : E₂.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hunif h2)).right
  by_contra hlt
  -- Phase 1: Every two sets in `splitOne ℱ` already overlap in at least `t - 1` points.
  have hge : t - 1 ≤ (E₁ ∩ E₂).card := by
    have hcap := hinter _ h1' _ h2'
    have hcap_eq : insert (Fin.last m) (E₁.map (Fin.castSuccEmb (n := m))) ∩
        insert (Fin.last m) (E₂.map (Fin.castSuccEmb (n := m))) =
        insert (Fin.last m) ((E₁ ∩ E₂).map (Fin.castSuccEmb (n := m))) := by
      ext x
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp
      · simp [Fin.castSucc_ne_last]
    have hnot : Fin.last m ∉ (E₁ ∩ E₂).map (Fin.castSuccEmb (n := m)) := by
      simp [Fin.castSucc_ne_last]
    rw [hcap_eq, Finset.card_insert_of_notMem hnot, Finset.card_map] at hcap
    omega
  -- Phase 2: Find a coordinate `u ∉ E₁ ∪ E₂` and shift `Fin.last m ↦ u` in `E₁`.
  have hunion_lt : (E₁ ∪ E₂).card < m := by
    have hiu := Finset.card_union_add_card_inter E₁ E₂
    omega
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (E₁ ∪ E₂).card < (univ : Finset (Fin m)).card by simpa using hunion_lt)
  have hu1 : u ∉ E₁ := fun h => hu (Finset.mem_union_left _ h)
  have hu2 : u ∉ E₂ := fun h => hu (Finset.mem_union_right _ h)
  have hA₁s : insert u.castSucc (E₁.map (Fin.castSuccEmb (n := m))) ∈ ℱ :=
    shiftSet_insert_last hu1 ▸ hsh u.castSucc (Fin.last m) (Fin.castSucc_lt_last u) _ h1'
  have hinter' := hinter _ hA₁s _ h2'
  have hcap : insert u.castSucc (E₁.map (Fin.castSuccEmb (n := m))) ∩
      insert (Fin.last m) (E₂.map (Fin.castSuccEmb (n := m))) =
      (E₁ ∩ E₂).map (Fin.castSuccEmb (n := m)) := by
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [(Fin.castSucc_ne_last u).symm, Fin.castSucc_ne_last]
    · by_cases hiu : i = u <;> simp [Fin.castSucc_ne_last, hiu, hu2]
  rw [hcap, Finset.card_map] at hinter'
  omega

/-- For a cross-intersecting pair `(ℰ₀, ℰ₁)` of `k`-uniform families where `ℰ₀` is left-shifted and
`2 * k - 1 ≤ m`, `(splitOne ℰ₀, splitOne ℰ₁)` remains cross-intersecting. -/
lemma splitOne_cross_of_shifted {m k : ℕ} (hk : 2 ≤ k) (hm : 2 * k - 1 ≤ m)
    {ℰ₀ ℰ₁ : Finset (Finset (Fin (m + 1)))}
    (hu0 : ℰ₀ ⊆ univ.powersetCard k) (hu1 : ℰ₁ ⊆ univ.powersetCard k)
    (hcross : ∀ A ∈ ℰ₀, ∀ B ∈ ℰ₁, (A ∩ B).Nonempty)
    (hsh0 : ∀ i j : Fin (m + 1), i < j → ∀ A ∈ ℰ₀, shiftSet i j A ∈ ℰ₀) :
    ∀ E ∈ splitOne ℰ₀, ∀ F ∈ splitOne ℰ₁, (E ∩ F).Nonempty := by
  intro E hE F hF
  have hE' := mem_splitOne_iff.mp hE
  have hF' := mem_splitOne_iff.mp hF
  have hEk : E.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hu0 hE)).right
  have hFk : F.card = k - 1 :=
    (Finset.mem_powersetCard.mp (splitOne_subset_powersetCard (by omega) hu1 hF)).right
  -- Pick a coordinate `u ∉ E ∪ F` and shift `Fin.last m ↦ u` in `E`.
  have hunion_lt : (E ∪ F).card < m :=
    lt_of_le_of_lt (Finset.card_union_le E F) (by omega)
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (E ∪ F).card < (univ : Finset (Fin m)).card by simpa using hunion_lt)
  have huE : u ∉ E := fun h => hu (Finset.mem_union_left _ h)
  have huF : u ∉ F := fun h => hu (Finset.mem_union_right _ h)
  have hAs : insert u.castSucc (E.map (Fin.castSuccEmb (n := m))) ∈ ℰ₀ :=
    shiftSet_insert_last huE ▸ hsh0 u.castSucc (Fin.last m) (Fin.castSucc_lt_last u) _ hE'
  obtain ⟨x, hx⟩ := hcross _ hAs _ hF'
  have hx' := Finset.mem_inter.mp hx
  refine Fin.lastCases (fun hx'' => ?_) (fun i hx'' => ?_) x hx'
  · simp [(Fin.castSucc_ne_last u).symm, Fin.castSucc_ne_last] at hx''
  · have hleft : i = u ∨ i ∈ E := by simpa [Fin.castSucc_ne_last] using hx''.left
    have hright : i ∈ F := by simpa [Fin.castSucc_ne_last] using hx''.right
    rcases hleft with rfl | hiE
    · exact absurd hright huF
    · exact ⟨i, Finset.mem_inter.mpr ⟨hiE, hright⟩⟩

end Splitting

end Cslib.Combinatorics.ExtremalSetFamily
