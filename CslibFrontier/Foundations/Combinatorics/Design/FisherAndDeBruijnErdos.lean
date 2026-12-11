/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UniformGram
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Majumdar's Nonuniform Fisher Inequality, Fisher's BIBD Theorem, and de Bruijn–Erdős

This module develops three foundational theorems of finite incidence geometry and block-design
theory purely over `ℕ` and `ℚ` (without `Real`, enforced by `assert_not_exists Real`):

1. **Majumdar's nonuniform Fisher inequality ([Majumdar1953]):** any injective family of nonempty
   subsets of a finite set `κ` whose distinct members pairwise meet in `lam` points satisfies
   `|ι| ≤ |κ|` (`majumdar_card_le_of_card_inter_eq`). When some set has size `lam`, complements are
   pairwise disjoint; otherwise the positive-definite nonuniform Gram bound
   `Fintype.card_le_of_dotProduct_eq_ite_diag` in
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.UniformGram` yields `|ι| ≤ |κ|` directly. This
   generalizes the uniform Fisher inequality in
   `CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown`.
2. **Fisher's BIBD parameter laws and inequality ([Fisher1940]):** general `(v, b, r, k, lam)`
   balanced incomplete block designs (`IsBIBD`), double-counting identities `v * r = b * k`
   (`IsBIBD.card_points_mul_point_eq`) and `r * (k - 1) = lam * (v - 1)`
   (`IsBIBD.point_mul_pred_eq`), and Fisher's inequality `v ≤ b`
   (`IsBIBD.card_points_le_card_blocks`).
3. **de Bruijn–Erdős linear-space theorem with equality characterization ([deBruijnErdos1948]):**
   for every finite linear space `L` on `|P| ≥ 2` points (`IsFiniteLinearSpace`), `|P| ≤ |L|`
   with equality `|L| = |P|` iff `L` is either a near-pencil (`IsNearPencil`) or a nondegenerate
   finite projective plane (`IsProjectivePlaneSpace`), and these two families are mutually
   exclusive (`de_bruijn_erdos_le_and_eq_iff`). The proof bridges `IsFiniteLinearSpace` to
   Mathlib's `Configuration.HasLines`, reusing `Configuration.HasLines.card_le`,
   `Configuration.HasLines.lineCount_eq_pointCount`, and `Configuration.HasLines.hasPoints`.

## Main definitions

* `Cslib.Combinatorics.Design.IsBIBD`: general `(v, b, r, k, lam)` balanced incomplete block design.
* `Cslib.Combinatorics.Design.IsFiniteLinearSpace`: nondegenerate finite linear space on `P`.
* `Cslib.Combinatorics.Design.IsNearPencil`: near-pencil linear space on `|P| ≥ 3` points.
* `Cslib.Combinatorics.Design.IsProjectivePlaneSpace`: nondegenerate finite projective plane of
  order `n ≥ 2` presented as a linear space.

## Main results

* `Cslib.Combinatorics.Design.majumdar_card_le_of_card_inter_eq`: Majumdar's nonuniform Fisher
  inequality.
* `Cslib.Combinatorics.Design.IsBIBD.card_points_mul_point_eq`: BIBD incidence count
  `v * r = b * k`.
* `Cslib.Combinatorics.Design.IsBIBD.point_mul_pred_eq`: BIBD pair count
  `r * (k - 1) = lam * (v - 1)`.
* `Cslib.Combinatorics.Design.IsBIBD.card_points_le_card_blocks`: Fisher's inequality `v ≤ b`.
* `Cslib.Combinatorics.Design.IsNearPencil.card`: every near-pencil on `P` has `|P|` lines.
* `Cslib.Combinatorics.Design.de_bruijn_erdos_le_and_eq_iff`: de Bruijn–Erdős inequality
  `|P| ≤ |L|` and complete near-pencil / projective-plane equality characterization.

## References

* [R. A. Fisher, *An examination of the different possible solutions of a problem in incomplete
  blocks*][Fisher1940]
* [N. G. de Bruijn and P. Erdős, *On a combinatorial problem*][deBruijnErdos1948]
* [K. N. Majumdar, *On some theorems in combinatorics relating to incomplete block
  designs*][Majumdar1953]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open Finset
open scoped BigOperators

/-! ### 1. Majumdar's nonuniform Fisher inequality -/

/-- **Majumdar's nonuniform Fisher inequality** ([Majumdar1953]): any injective family of nonempty
subsets of `κ` whose distinct members pairwise meet in `lam` points satisfies `|ι| ≤ |κ|`. -/
theorem majumdar_card_le_of_card_inter_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Finset κ) {lam : ℕ} (hInj : Function.Injective A) (hNe : ∀ i : ι, (A i).Nonempty)
    (hInter : ∀ i j : ι, i ≠ j → (A i ∩ A j).card = lam) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  by_cases hle1 : Fintype.card ι ≤ 1
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · omega
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
      have hκ : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨(hNe i₀).choose⟩
      omega
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hge_lam (i : ι) : lam ≤ (A i).card := by
      obtain ⟨j, hij⟩ := exists_ne i
      exact (hInter i j hij.symm).symm.trans_le (card_le_card inter_subset_left)
    by_cases hex : ∃ i₀ : ι, (A i₀).card = lam
    · obtain ⟨i₀, hi₀⟩ := hex
      have hlam_pos : 1 ≤ lam := hi₀ ▸ card_pos.mpr (hNe i₀)
      have hsub (i : ι) : A i₀ ⊆ A i := by
        rcases eq_or_ne i i₀ with rfl | h
        · exact Subset.rfl
        · have heq : A i ∩ A i₀ = A i₀ :=
            eq_of_subset_of_card_le inter_subset_right (by rw [hInter i i₀ h, hi₀])
          exact heq ▸ inter_subset_left
      have hpick : ∀ i ∈ (univ : Finset ι).erase i₀, ∃ x ∈ univ \ A i₀, x ∈ A i \ A i₀ := by
        intro i hi
        have hne : i ≠ i₀ := ne_of_mem_erase hi
        have hne_sd : (A i \ A i₀).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
          exact hne (hInj (Subset.antisymm hemp (hsub i)))
        obtain ⟨x, hx⟩ := hne_sd
        exact ⟨x, mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩, hx⟩
      choose f hf_mem hf_in using hpick
      have hcard_le : ((univ : Finset ι).erase i₀).card ≤ (univ \ A i₀).card := by
        refine card_le_card_of_injOn (fun i => if hi : i ∈ univ.erase i₀ then f i hi
            else (hNe i₀).choose) (fun i hi => by
              simp only [Finset.mem_coe, Finset.mem_coe.mp hi, ↓reduceDIte]
              exact hf_mem i (Finset.mem_coe.mp hi))
            (fun i hi j hj heq => ?_)
        simp only [Finset.mem_coe.mp hi, Finset.mem_coe.mp hj, ↓reduceDIte] at heq
        by_contra hne
        have heq_inter : A i₀ = A i ∩ A j :=
          eq_of_subset_of_card_le (subset_inter (hsub i) (hsub j)) (by rw [hInter i j hne, hi₀])
        have hxi := mem_sdiff.mp (hf_in i hi)
        have hxj := mem_sdiff.mp (heq ▸ hf_in j hj)
        exact hxi.2 (heq_inter ▸ mem_inter.mpr ⟨hxi.1, hxj.1⟩)
      rw [card_erase_of_mem (mem_univ _), card_sdiff_of_subset (subset_univ _),
        card_univ, card_univ, hi₀] at hcard_le
      omega
    · push Not at hex
      refine Fintype.card_le_of_dotProduct_eq_ite_diag (K := ℚ)
        (fun i x => if x ∈ A i then 1 else 0) (fun i => ((A i).card : ℚ)) (lam : ℚ)
        (fun i j => ?_) (Nat.cast_nonneg lam)
        (fun i => Nat.cast_lt.mpr (lt_of_le_of_ne (hge_lam i) (Ne.symm (hex i))))
      have hdot : (fun x => if x ∈ A i then (1 : ℚ) else 0) ⬝ᵥ
          (fun x => if x ∈ A j then (1 : ℚ) else 0) = ((A i ∩ A j).card : ℚ) := by
        simp only [dotProduct, mul_ite, mul_one, mul_zero, ← ite_and, sum_boole]
        congr 2
        ext x
        simp [and_comm]
      rw [hdot]
      split_ifs with h
      · subst h; rw [inter_self]
      · rw [hInter i j h]

/-! ### 2. Balanced incomplete block designs and Fisher's inequality -/

/-- General `(v, b, r, k, lam)` balanced incomplete block design (`BIBD`) on finite point and block
types `P, B`. -/
structure IsBIBD {P B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v b r k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = b
  card_block : ∀ bl : B, (univ.filter fun p : P => inc p bl = true).card = k
  card_point : ∀ p : P, (univ.filter fun bl : B => inc p bl = true).card = r
  card_pair : ∀ p₁ p₂ : P, p₁ ≠ p₂ →
    (univ.filter fun bl : B => inc p₁ bl = true ∧ inc p₂ bl = true).card = lam

/-- **BIBD incidence-count law:** `v * r = b * k`. -/
theorem IsBIBD.card_points_mul_point_eq {P B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam) :
    v * r = b * k := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset P)) (t := (univ : Finset B)) (r := fun p bl => inc p bl = true)
  simp only [bipartiteAbove, bipartiteBelow, hD.card_point, hD.card_block, sum_const, card_univ,
    hD.card_points, hD.card_blocks, smul_eq_mul] at h
  exact h

/-- **BIBD pair-count law:** `r * (k - 1) = lam * (v - 1)` whenever `1 ≤ v`. -/
theorem IsBIBD.point_mul_pred_eq {P B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam) (hv : 1 ≤ v) :
    r * (k - 1) = lam * (v - 1) := by
  classical
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by rw [hD.card_points]; omega : 0 < Fintype.card P)
  let Bp₀ : Finset B := univ.filter fun bl => inc p₀ bl = true
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Bp₀) (t := (univ : Finset P).erase p₀) (r := fun bl p => inc p bl = true)
  have hL : ∑ bl ∈ Bp₀, ((univ.erase p₀).bipartiteAbove (fun bl p => inc p bl = true) bl).card =
      r * (k - 1) := by
    calc _ = ∑ _bl ∈ Bp₀, (k - 1) := sum_congr rfl fun bl hbl => by
            have heq : (univ.erase p₀).bipartiteAbove (fun bl p => inc p bl = true) bl =
                (univ.filter fun p => inc p bl = true).erase p₀ := by
              ext p; simp [bipartiteAbove, and_comm]
            rw [heq, card_erase_of_mem (s := univ.filter fun p => inc p bl = true)
              (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hbl).2⟩), hD.card_block bl]
      _ = r * (k - 1) := by rw [sum_const, hD.card_point p₀, smul_eq_mul]
  have hR : ∑ p ∈ univ.erase p₀, (Bp₀.bipartiteBelow (fun bl p => inc p bl = true) p).card =
      lam * (v - 1) := by
    calc _ = ∑ _p ∈ univ.erase p₀, lam := sum_congr rfl fun p hp => by
            have heq : Bp₀.bipartiteBelow (fun bl p => inc p bl = true) p =
                univ.filter fun bl => inc p₀ bl = true ∧ inc p bl = true := by
              ext bl; simp [bipartiteBelow, Bp₀]
            rw [heq, hD.card_pair p₀ p (ne_of_mem_erase hp).symm]
      _ = lam * (v - 1) := by
            rw [sum_const, card_erase_of_mem (mem_univ p₀), card_univ, hD.card_points, smul_eq_mul,
              mul_comm]
  rw [← hL, ← hR]
  exact h

/-- **Fisher's inequality** ([Fisher1940]): every nontrivial BIBD (`2 ≤ v`, `1 ≤ lam`, `k < v`)
satisfies `v ≤ b`. -/
theorem IsBIBD.card_points_le_card_blocks {P B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) (hkv : k < v) : v ≤ b := by
  classical
  have hvr := hD.card_points_mul_point_eq
  have hrk := hD.point_mul_pred_eq (by omega)
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · have : 0 < lam * (v - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact hpos
  let A : P → Finset B := fun p => univ.filter fun bl => inc p bl = true
  have hInter (p₁ p₂ : P) (hne : p₁ ≠ p₂) : (A p₁ ∩ A p₂).card = lam := by
    rw [show A p₁ ∩ A p₂ = univ.filter fun bl => inc p₁ bl = true ∧ inc p₂ bl = true by
      ext bl; simp [A]]
    exact hD.card_pair p₁ p₂ hne
  have hInj : Function.Injective A := fun p₁ p₂ heq => by
    by_contra hne
    have hrlam : r = lam := by
      calc r = (A p₁).card := (hD.card_point p₁).symm
        _ = (A p₁ ∩ A p₂).card := by rw [heq, inter_self]
        _ = lam := hInter p₁ p₂ hne
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have : 0 < v * r := Nat.mul_pos (by omega) hr_pos
        omega
      · exact hpos
    rw [hrlam] at hrk
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < lam) hrk
    omega
  have hmaj := majumdar_card_le_of_card_inter_eq A hInj
    (fun p => card_pos.mp (by rw [hD.card_point p]; omega)) hInter
  rwa [hD.card_points, hD.card_blocks] at hmaj

/-! ### 3. Finite linear spaces and the de Bruijn–Erdős theorem -/

/-- Nondegenerate finite linear space on `P`: every line has `2 ≤ |ℓ| < |P|`, and every two
distinct points lie on a unique line in `L`. -/
structure IsFiniteLinearSpace {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop where
  two_le_card : ∀ ℓ ∈ L, 2 ≤ ℓ.card
  card_lt_univ : ∀ ℓ ∈ L, ℓ.card < Fintype.card P
  existsUnique_line : ∀ p q : P, p ≠ q → ∃! ℓ : Finset P, ℓ ∈ L ∧ p ∈ ℓ ∧ q ∈ ℓ

/-- A near-pencil on `P` (`|P| ≥ 3`): one line `univ.erase p₀` of size `|P| - 1` together with the
`|P| - 1` two-point lines `{p₀, q}` (`q ≠ p₀`). -/
@[expose] def IsNearPencil {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  3 ≤ Fintype.card P ∧ ∃ p₀ : P,
    L = insert (univ.erase p₀) ((univ.erase p₀).image fun q => ({p₀, q} : Finset P))

/-- Every near-pencil on `P` has exactly `|P|` lines. -/
theorem IsNearPencil.card {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hNP : IsNearPencil L) :
    L.card = Fintype.card P := by
  obtain ⟨hP3, p₀, rfl⟩ := hNP
  have hnot : univ.erase p₀ ∉ (univ.erase p₀).image fun q => ({p₀, q} : Finset P) := by
    intro hm
    obtain ⟨q, _, hq⟩ := mem_image.mp hm
    exact (mem_erase.mp (hq ▸ mem_insert_self p₀ {q})).1 rfl
  have hinj : Set.InjOn (fun q => ({p₀, q} : Finset P)) ↑(univ.erase p₀) := by
    intro q₁ hq₁ q₂ _ heq
    dsimp only at heq
    have hm : q₁ ∈ ({p₀, q₂} : Finset P) := heq ▸ mem_insert_of_mem (mem_singleton_self q₁)
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_left (ne_of_mem_erase hq₁)
  rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_erase_of_mem (mem_univ p₀),
    card_univ]
  omega

/-- A nondegenerate projective-plane linear space of order `n ≥ 2` on `P`. -/
@[expose] def IsProjectivePlaneSpace {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Fintype.card P = n ^ 2 + n + 1 ∧ L.card = n ^ 2 + n + 1 ∧
    (∀ ℓ ∈ L, ℓ.card = n + 1) ∧
    ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → (ℓ₁ ∩ ℓ₂).card = 1

section LinearSpaceHelpers

/-- Wrapper type of lines in `L` for bridging `IsFiniteLinearSpace` to
`Configuration.HasLines`. -/
private structure LineRef {P : Type*} (L : Finset (Finset P)) where
  val : Finset P
  mem : val ∈ L

private theorem LineRef.ext {P : Type*} {L : Finset (Finset P)} {a b : LineRef L}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private instance {P : Type*} (L : Finset (Finset P)) : Membership P (LineRef L) :=
  ⟨fun l p => p ∈ l.val⟩

private instance {P : Type*} [DecidableEq P] (L : Finset (Finset P)) :
    DecidableEq (LineRef L) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨LineRef.ext, congrArg LineRef.val⟩

private def lineRefEquiv {P : Type*} (L : Finset (Finset P)) :
    LineRef L ≃ {ℓ : Finset P // ℓ ∈ L} where
  toFun l := ⟨l.val, l.mem⟩
  invFun l := ⟨l.val, l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {P : Type*} (L : Finset (Finset P)) : Fintype (LineRef L) :=
  Fintype.ofEquiv _ (lineRefEquiv L).symm

private theorem card_lineRef {P : Type*} (L : Finset (Finset P)) :
    Fintype.card (LineRef L) = L.card := by
  rw [Fintype.card_congr (lineRefEquiv L), Fintype.card_coe]

private theorem exists_line_notMem {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) (p : P) :
    ∃ ℓ ∈ L, p ∉ ℓ := by
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hqp⟩ := exists_ne p
  obtain ⟨ℓ₁, ⟨hℓ₁L, hp1, hq1⟩, _⟩ := hL.existsUnique_line p q hqp.symm
  obtain ⟨r, _, hr_not⟩ := exists_mem_notMem_of_card_lt_card (s := ℓ₁) (t := univ)
    (by rw [card_univ]; exact hL.card_lt_univ ℓ₁ hℓ₁L)
  obtain ⟨ℓ₂, ⟨hℓ₂L, hq2, hr2⟩, _⟩ := hL.existsUnique_line q r (fun h => hr_not (h ▸ hq1))
  refine ⟨ℓ₂, hℓ₂L, fun hp2 => ?_⟩
  obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q hqp.symm
  exact hr_not (((huniq ℓ₂ ⟨hℓ₂L, hp2, hq2⟩).trans (huniq ℓ₁ ⟨hℓ₁L, hp1, hq1⟩).symm) ▸ hr2)

@[instance_reducible]
private noncomputable def hasLinesOfLinearSpace {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) :
    Configuration.HasLines P (LineRef L) where
  exists_point l := by
    obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card (s := l.val) (t := univ)
      (by rw [card_univ]; exact hL.card_lt_univ l.val l.mem)
    exact ⟨p, hp⟩
  exists_line p := by
    obtain ⟨ℓ, hℓL, hp⟩ := exists_line_notMem hP hL p
    exact ⟨⟨ℓ, hℓL⟩, hp⟩
  eq_or_eq {p₁ p₂ l₁ l₂} h₁ h₂ h₃ h₄ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p₁ p₂ hp
      exact Or.inr (LineRef.ext ((huniq l₁.val ⟨l₁.mem, h₁, h₂⟩).trans
        (huniq l₂.val ⟨l₂.mem, h₃, h₄⟩).symm))
  mkLine {p₁ p₂} h :=
    ⟨Classical.choose (hL.existsUnique_line p₁ p₂ h),
      (Classical.choose_spec (hL.existsUnique_line p₁ p₂ h)).1.1⟩
  mkLine_ax {p₁ p₂} h := (Classical.choose_spec (hL.existsUnique_line p₁ p₂ h)).1.2

private theorem pointCount_lineRef {P : Type*}
    {L : Finset (Finset P)} (l : LineRef L) :
    Configuration.pointCount P l = l.val.card := by
  let _ : Fintype {p : P // p ∈ l} := inferInstanceAs (Fintype ↥l.val)
  rw [Configuration.pointCount, Nat.card_eq_fintype_card]
  exact Fintype.card_coe l.val

private theorem lineCount_lineRef {P : Type*} [DecidableEq P]
    {L : Finset (Finset P)} (p : P) :
    Configuration.lineCount (LineRef L) p = (L.filter fun ℓ => p ∈ ℓ).card := by
  classical
  rw [Configuration.lineCount, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun l => ⟨l.val.val, mem_filter.mpr ⟨l.val.mem, l.property⟩⟩,
     fun l => ⟨⟨l.val, (mem_filter.mp l.property).1⟩, (mem_filter.mp l.property).2⟩,
     fun _ => rfl, fun _ => rfl⟩

private theorem sum_card_sub_one_eq_card_sub_one {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L) (p : P) :
    ∑ ℓ ∈ L.filter (fun ℓ => p ∈ ℓ), (ℓ.card - 1) = Fintype.card P - 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(L.filter fun ℓ => p ∈ ℓ) : Set (Finset P))
      (fun ℓ => ℓ.erase p) := fun ℓ₁ h1 ℓ₂ h2 hne =>
    disjoint_left.mpr fun q hq1 hq2 => by
      obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q (ne_of_mem_erase hq1).symm
      exact hne ((huniq ℓ₁ ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2, mem_of_mem_erase hq1⟩).trans
        (huniq ℓ₂ ⟨(mem_filter.mp h2).1, (mem_filter.mp h2).2, mem_of_mem_erase hq2⟩).symm)
  have hbiUnion : (L.filter fun ℓ => p ∈ ℓ).biUnion (fun ℓ => ℓ.erase p) = univ.erase p := by
    ext q
    simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
    refine ⟨fun ⟨_, _, hqp, _⟩ => hqp, fun hqp => ?_⟩
    obtain ⟨ℓ, ⟨hℓL, hpℓ, hqℓ⟩, _⟩ := hL.existsUnique_line p q hqp.symm
    exact ⟨ℓ, ⟨hℓL, hpℓ⟩, hqp, hqℓ⟩
  have hcard := card_biUnion hdisj
  rw [hbiUnion, card_erase_of_mem (mem_univ p), card_univ] at hcard
  rw [hcard]
  exact sum_congr rfl fun ℓ hℓ => (card_erase_of_mem (mem_filter.mp hℓ).2).symm

private theorem isNearPencil_of_card_sdiff_eq_one {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L) (hEq : L.card = Fintype.card P)
    {ℓ₀ : Finset P} (hℓ₀L : ℓ₀ ∈ L) (hdiff : (univ \ ℓ₀).card = 1) :
    IsNearPencil L := by
  obtain ⟨p₀, hp₀_eq⟩ := card_eq_one.mp hdiff
  have hℓ₀_eq : ℓ₀ = univ.erase p₀ := by
    ext x
    have hmem : x ∈ univ \ ℓ₀ ↔ x = p₀ := by rw [hp₀_eq, mem_singleton]
    simp only [mem_sdiff, mem_univ, true_and, mem_erase, and_true] at hmem ⊢
    tauto
  have hv_ge3 : 3 ≤ Fintype.card P := by
    have := hL.two_le_card ℓ₀ hℓ₀L
    have := hL.card_lt_univ ℓ₀ hℓ₀L
    omega
  refine ⟨hv_ge3, p₀, eq_of_subset_of_card_le ?_ (by rw [IsNearPencil.card ⟨hv_ge3, p₀, rfl⟩, hEq])⟩
  intro ℓ hℓL
  by_cases h : ℓ = ℓ₀
  · rw [h, hℓ₀_eq]; exact mem_insert_self _ _
  · apply mem_insert_of_mem
    have hle1 : (ℓ ∩ ℓ₀).card ≤ 1 := by
      by_contra hgt
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (ℓ ∩ ℓ₀).card)
      obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q hpq
      exact h ((huniq ℓ ⟨hℓL, (mem_inter.mp hp).1, (mem_inter.mp hq).1⟩).trans
        (huniq ℓ₀ ⟨hℓ₀L, (mem_inter.mp hp).2, (mem_inter.mp hq).2⟩).symm)
    have hp0_in : p₀ ∈ ℓ := by
      by_contra hnot
      have hsub : ℓ ⊆ ℓ₀ := fun x hx =>
        hℓ₀_eq ▸ mem_erase.mpr ⟨fun hx0 => hnot (hx0 ▸ hx), mem_univ x⟩
      have := hL.two_le_card ℓ hℓL
      rw [← inter_eq_left.mpr hsub] at this
      omega
    have hsub_er : ℓ.erase p₀ ⊆ ℓ₀ := fun x hx =>
      hℓ₀_eq ▸ mem_erase.mpr ⟨ne_of_mem_erase hx, mem_univ x⟩
    have hcard_er : (ℓ.erase p₀).card = 1 := by
      have hle : (ℓ.erase p₀).card ≤ 1 := by
        rw [← inter_eq_left.mpr hsub_er]
        exact (card_le_card (inter_subset_inter_right (erase_subset p₀ ℓ))).trans hle1
      have hge : 1 ≤ (ℓ.erase p₀).card := by
        rw [card_erase_of_mem hp0_in]; have := hL.two_le_card ℓ hℓL; omega
      omega
    obtain ⟨q, hq⟩ := card_eq_one.mp hcard_er
    refine mem_image.mpr
      ⟨q, mem_erase.mpr ⟨ne_of_mem_erase (hq ▸ mem_singleton_self q), mem_univ q⟩, ?_⟩
    ext x
    have : x ∈ ℓ ↔ x = p₀ ∨ x ∈ ℓ.erase p₀ := by by_cases hx : x = p₀ <;> simp [hx, hp0_in]
    simp [this, hq]

end LinearSpaceHelpers

/-- **de Bruijn–Erdős finite linear space theorem** ([deBruijnErdos1948]): every finite linear
space `L` on `|P| ≥ 2` points satisfies `|P| ≤ |L|`, with equality `|L| = |P|` iff `L` is either a
near-pencil or a nondegenerate finite projective plane (mutually exclusive). -/
theorem de_bruijn_erdos_le_and_eq_iff {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) :
    Fintype.card P ≤ L.card ∧
      ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) ∧
      (L.card = Fintype.card P ↔ IsNearPencil L ∨ IsProjectivePlaneSpace L) := by
  classical
  let _ : Configuration.HasLines P (LineRef L) := hasLinesOfLinearSpace hP hL
  have hle : Fintype.card P ≤ L.card := by
    simpa only [card_lineRef] using Configuration.HasLines.card_le P (LineRef L)
  have hexcl : ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) := by
    rintro ⟨⟨hP3, p₀, hNP⟩, ⟨n, hn2, _, _, hcard_n, _⟩⟩
    obtain ⟨q, hq⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_univ p₀), card_univ]; omega :
      0 < (univ.erase p₀).card)
    have h2 : ({p₀, q} : Finset P).card = 2 := card_pair (ne_of_mem_erase hq).symm
    have h3 := hcard_n {p₀, q} (hNP ▸ mem_insert_of_mem (mem_image.mpr ⟨q, hq, rfl⟩))
    omega
  refine ⟨hle, hexcl, ⟨fun hEq => ?_, fun h => h.elim IsNearPencil.card
    (fun ⟨_, _, hcardP, hcardL, _, _⟩ => hcardL.trans hcardP.symm)⟩⟩
  have hPL : Fintype.card P = Fintype.card (LineRef L) := by rw [card_lineRef, hEq]
  let _ : Configuration.HasPoints P (LineRef L) := Configuration.HasLines.hasPoints hPL
  have hdeg_eq {p : P} {ℓ : Finset P} (hℓL : ℓ ∈ L) (hp : p ∉ ℓ) :
      ℓ.card = (L.filter fun ℓ' => p ∈ ℓ').card := by
    have h := Configuration.HasLines.lineCount_eq_pointCount hPL (p := p) (l := ⟨ℓ, hℓL⟩) hp
    rwa [lineCount_lineRef, pointCount_lineRef, eq_comm] at h
  have hinter_one {ℓ₁ ℓ₂ : Finset P} (h1 : ℓ₁ ∈ L) (h2 : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂) :
      (ℓ₁ ∩ ℓ₂).card = 1 := by
    obtain ⟨p, hp, huniq⟩ := Configuration.HasPoints.existsUnique_point P (LineRef L)
      ⟨ℓ₁, h1⟩ ⟨ℓ₂, h2⟩ (fun h => hne (congrArg LineRef.val h))
    rw [show ℓ₁ ∩ ℓ₂ = {p} from by
      ext q
      simp only [mem_inter, mem_singleton]
      exact ⟨huniq q, fun hq => hq ▸ hp⟩, card_singleton]
  obtain ⟨ℓ_max, hℓ_maxL, hmax⟩ := L.exists_max_image card (card_pos.mp (by omega))
  set k_max : ℕ := ℓ_max.card
  by_cases hunif : ∀ ℓ ∈ L, ℓ.card = k_max
  · have hr_all (p : P) : (L.filter fun ℓ => p ∈ ℓ).card = k_max := by
      obtain ⟨ℓ, hℓL, hp⟩ := exists_line_notMem hP hL p
      exact (hdeg_eq hℓL hp).symm.trans (hunif ℓ hℓL)
    obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
    have hv_quad : Fintype.card P - 1 = k_max * (k_max - 1) := by
      rw [← sum_card_sub_one_eq_card_sub_one hL p₀,
        sum_congr rfl fun ℓ hℓ => by rw [hunif ℓ (mem_filter.mp hℓ).1], sum_const, smul_eq_mul,
        hr_all p₀]
    have hk2 : 2 ≤ k_max := hL.two_le_card ℓ_max hℓ_maxL
    set n : ℕ := k_max - 1
    have hv_n : Fintype.card P = n ^ 2 + n + 1 := by
      have hk_eq : k_max = n + 1 := by omega
      calc Fintype.card P = (Fintype.card P - 1) + 1 := by omega
        _ = (n + 1) * n + 1 := by rw [hv_quad, hk_eq]
        _ = n ^ 2 + n + 1 := by ring
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ n) with hn1 | hn2
    · refine Or.inl (isNearPencil_of_card_sdiff_eq_one hL hEq hℓ_maxL ?_)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hv_n, ← hn1]
      change 1 ^ 2 + 1 + 1 - k_max = 1
      omega
    · exact Or.inr ⟨n, by omega, hv_n, hEq.trans hv_n,
        fun ℓ hℓ => (hunif ℓ hℓ).trans (by omega), fun ℓ₁ h1 ℓ₂ h2 hne => hinter_one h1 h2 hne⟩
  · push Not at hunif
    obtain ⟨ℓ', hℓ'L, hne_k⟩ := hunif
    have hlt_k : ℓ'.card < k_max := lt_of_le_of_ne (hmax ℓ' hℓ'L) hne_k
    refine Or.inl (isNearPencil_of_card_sdiff_eq_one hL hEq hℓ_maxL ?_)
    have hpos : 1 ≤ (univ \ ℓ_max).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      exact Nat.sub_pos_of_lt (hL.card_lt_univ ℓ_max hℓ_maxL)
    by_contra hne1
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := one_lt_card.mp (by omega : 1 < (univ \ ℓ_max).card)
    have hmem' (p : P) (hp : p ∉ ℓ_max) : p ∈ ℓ' := by
      by_contra hnot
      exact hlt_k.ne ((hdeg_eq hℓ'L hnot).trans (hdeg_eq hℓ_maxL hp).symm)
    obtain ⟨q₀, hq₀_eq⟩ := card_eq_one.mp
      (hinter_one hℓ_maxL hℓ'L (fun h => (mem_sdiff.mp hp₁).2 (h ▸ hmem' p₁ (mem_sdiff.mp hp₁).2)))
    have hq₀ : q₀ ∈ ℓ_max ∩ ℓ' := hq₀_eq ▸ mem_singleton_self q₀
    have hq_not' (q : P) (hq : q ∈ ℓ_max.erase q₀) : q ∉ ℓ' := fun h =>
      (ne_of_mem_erase hq) (mem_singleton.mp (hq₀_eq ▸ mem_inter.mpr ⟨mem_of_mem_erase hq, h⟩))
    have hk3 : 3 ≤ k_max := by
      have := hL.two_le_card ℓ' hℓ'L
      omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := one_lt_card.mp (by
      rw [card_erase_of_mem (mem_inter.mp hq₀).1]
      omega : 1 < (ℓ_max.erase q₀).card)
    obtain ⟨ℓ₁, ⟨hℓ₁L, hp2_1, hq1_1⟩, _⟩ :=
      hL.existsUnique_line p₂ q₁ (fun h => (mem_sdiff.mp hp₂).2 (h ▸ mem_of_mem_erase hq₁))
    have hp1_not1 : p₁ ∉ ℓ₁ := fun hp1_1 => by
      obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p₁ p₂ hp12
      exact hq_not' q₁ hq₁ (((huniq ℓ₁ ⟨hℓ₁L, hp1_1, hp2_1⟩).trans
        (huniq ℓ' ⟨hℓ'L, hmem' p₁ (mem_sdiff.mp hp₁).2, hmem' p₂ (mem_sdiff.mp hp₂).2⟩).symm) ▸
        hq1_1)
    have hq2_not1 : q₂ ∉ ℓ₁ := fun hq2_1 => by
      obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hq12
      exact (mem_sdiff.mp hp₂).2 (((huniq ℓ₁ ⟨hℓ₁L, hq1_1, hq2_1⟩).trans
        (huniq ℓ_max ⟨hℓ_maxL, mem_of_mem_erase hq₁, mem_of_mem_erase hq₂⟩).symm) ▸ hp2_1)
    exact hlt_k.ne (((hdeg_eq hℓ'L (hq_not' q₂ hq₂)).trans (hdeg_eq hℓ₁L hq2_not1).symm).trans
      ((hdeg_eq hℓ₁L hp1_not1).trans (hdeg_eq hℓ_maxL (mem_sdiff.mp hp₁).2).symm))

/-! ### Non-vacuity witnesses -/

/-- Concrete non-vacuity witness: the triangle on `Fin 3` is a finite linear space and a
near-pencil attaining equality `|L| = |P| = 3`. -/
private example :
    let L : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    IsFiniteLinearSpace L ∧ IsNearPencil L := by
  refine ⟨⟨by decide, by decide, ?_⟩, by decide, 0, by decide⟩
  intro p q hpq
  refine ⟨{p, q}, ?_, fun ℓ ⟨hℓ, hp, hq⟩ => ?_⟩
  · fin_cases p <;> fin_cases q <;> first | exact (hpq rfl).elim | decide
  · simp only [mem_insert, mem_singleton] at hℓ
    fin_cases p <;> fin_cases q <;> first
      | exact (hpq rfl).elim
      | (rcases hℓ with rfl | rfl | rfl <;> first
          | decide | exact absurd hp (by decide) | exact absurd hq (by decide))

/-- Concrete non-vacuity witness: the Fano plane on `Fin 7` (cyclic difference set `{0, 1, 3}`)
is a `(7, 7, 3, 3, 1)` BIBD. -/
private example :
    IsBIBD (fun (p b : Fin 7) => decide (p = b ∨ p = b + 1 ∨ p = b + 3)) 7 7 3 3 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end Cslib.Combinatorics.Design
