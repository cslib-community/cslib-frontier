/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.Hanf
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Threshold Hanf locality for bounded-ball finite structures

In `CslibFrontier.Logics.FirstOrder.Locality.Hanf`, Hanf's theorem requires a bijection between
two finite structures matching points with isomorphic radius-`R` neighborhoods (so every
neighborhood type occurs with the exact same multiplicity). On bounded-degree (more generally,
bounded-ball) finite structures, exact multiplicity agreement is not needed: agreement up to a
finite threshold `t` exceeding `n * B` (where `B` bounds the cardinality of every
radius-`(2 * R + 1)` single-point ball) already implies that Duplicator wins the `n`-round
Ehrenfeucht–Fraïssé game, and hence that the two structures satisfy the same relational first-order
sentences of quantifier rank at most `n` [GiammarresiRestivoSeibertThomas1996],
[GiammarresiRestivo1997], [Libkin2004].

## Main definitions

* `Cslib.Logic.FO.Locality.ThresholdHanf`: threshold-`t` agreement on radius-`R` singleton
  neighborhood isomorphism counts between two structures.

## Main results

* `Cslib.Logic.FO.Locality.ThresholdHanf.symm`, `Cslib.Logic.FO.Locality.ThresholdHanf.mono`:
  symmetry and downward monotonicity in the radius.
* `Cslib.Logic.FO.Locality.ThresholdHanf.of_refinement`: threshold-`t` agreement on a finite
  refining invariant implies `ThresholdHanf`.
* `Cslib.Logic.FO.Locality.ThresholdHanf.duplicatorWins`,
  `Cslib.Logic.FO.Locality.ThresholdHanf.realize_sentence_iff`: threshold Hanf locality for
  Ehrenfeucht–Fraïssé games and relational first-order sentences on bounded-ball finite structures.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §8.2
* [D. Giammarresi, A. Restivo, S. Seibert, and W. Thomas, *Monadic Second-Order Logic over
  Rectangular Pictures and Recognizability by Tiling Systems*][GiammarresiRestivoSeibertThomas1996]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Chapter 4
-/

public section

open FirstOrder Language Structure

namespace Cslib.Logic.FO.Locality

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-! ### Threshold arithmetic and fiber-sum helpers -/

private theorem min_sum_eq_of_forall_min_eq {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, min (f i) t = min (g i) t) :
    min (∑ i ∈ s, f i) t = min (∑ i ∈ s, g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    omega

private theorem ncard_eq_sum_fibers {α Q : Type*} [Finite α]
    (κ : α → Q) (S : Set α) (good : Finset Q)
    (hS : ∀ x, x ∈ S ↔ κ x ∈ good) :
    S.ncard = ∑ q ∈ good, ({x : α | κ x = q}).ncard := by
  classical
  let _ := Fintype.ofFinite α
  have hcard : ∀ T : Set α, T.ncard = (Finset.univ.filter fun x => x ∈ T).card := fun T => by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  rw [hcard S]
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp [hS]
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-! ### Threshold Hanf equivalence -/

variable (L) in
/-- Two `L`-structures `M` and `N` are **threshold-`t` Hanf-equivalent at radius `R`** when
every radius-`R` singleton neighborhood isomorphism class has the same cardinality up to
threshold `t` in `M` and in `N`. -/
def ThresholdHanf (R t : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  (∀ c : M, min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.ncard) t =
            min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.ncard) t) ∧
  (∀ d : N, min ({x : M | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => x)}.ncard) t =
            min ({y : N | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => y)}.ncard) t)

theorem thresholdHanf_iff {R t : ℕ} :
    ThresholdHanf L R t M N ↔
      (∀ c : M, min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.ncard) t =
                min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.ncard) t) ∧
      (∀ d : N, min ({x : M | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => x)}.ncard) t =
                min ({y : N | NbhdIso L R (fun _ : Fin 1 => d) (fun _ : Fin 1 => y)}.ncard) t) :=
  Iff.rfl

theorem ThresholdHanf.symm {R t : ℕ} (h : ThresholdHanf L R t M N) : ThresholdHanf L R t N M :=
  ⟨fun d => (h.2 d).symm, fun c => (h.1 c).symm⟩

/-- One direction of `ThresholdHanf.of_refinement`: comparing counts of points with radius-`R`
neighborhood isomorphic to a center `c : M`. -/
private theorem min_ncard_nbhdIso_of_refinement {Q : Type*} [Finite M] [Finite N] [Finite Q]
    [Nonempty M] {R t : ℕ} (κM : M → Q) (κN : N → Q)
    (hMM : ∀ x₁ x₂ : M, κM x₁ = κM x₂ → NbhdIso L R (fun _ : Fin 1 => x₁) (fun _ : Fin 1 => x₂))
    (hMN : ∀ (x : M) (y : N), κM x = κN y →
      NbhdIso L R (fun _ : Fin 1 => x) (fun _ : Fin 1 => y))
    (hcnt : ∀ q : Q, min ({x : M | κM x = q}.ncard) t = min ({y : N | κN y = q}.ncard) t)
    (c : M) :
    min ({x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}.ncard) t =
    min ({y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}.ncard) t := by
  by_cases ht : t = 0
  · simp [ht]
  classical
  let _ := Fintype.ofFinite Q
  let good : Finset Q := Finset.univ.filter fun q =>
    ∃ x : M, κM x = q ∧ NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)
  have hM : ∀ x : M, NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x) ↔ κM x ∈ good := by
    intro x
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨x, rfl, hx⟩, fun ⟨x₀, hq, hx₀⟩ => hx₀.trans (hMM x₀ x hq)⟩
  have hN : ∀ y : N, NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y) ↔ κN y ∈ good := by
    intro y
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hpos : 0 < ({y' : N | κN y' = κN y}).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.2 ⟨y, rfl⟩
      have hmin := hcnt (κN y)
      have hMpos : 0 < ({x : M | κM x = κN y}).ncard := by omega
      obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).1 hMpos
      exact ⟨x₀, hx₀, hy.trans (hMN x₀ y hx₀).symm⟩
    · rintro ⟨x₀, hq, hx₀⟩
      exact hx₀.trans (hMN x₀ y hq)
  rw [ncard_eq_sum_fibers κM _ good hM, ncard_eq_sum_fibers κN _ good hN]
  exact min_sum_eq_of_forall_min_eq good _ _ t fun q _ => hcnt q

/-- If invariants `κM : M → Q` and `κN : N → Q` into a finite type `Q` refine radius-`R`
neighborhood isomorphism and have equal fiber counts up to threshold `t`, then `M` and `N` are
threshold-`t` Hanf-equivalent at radius `R`. -/
theorem ThresholdHanf.of_refinement {Q : Type*} [Finite M] [Finite N] [Finite Q]
    [Nonempty M] [Nonempty N] {R t : ℕ} (κM : M → Q) (κN : N → Q)
    (hMM : ∀ x₁ x₂ : M, κM x₁ = κM x₂ → NbhdIso L R (fun _ : Fin 1 => x₁) (fun _ : Fin 1 => x₂))
    (hNN : ∀ y₁ y₂ : N, κN y₁ = κN y₂ → NbhdIso L R (fun _ : Fin 1 => y₁) (fun _ : Fin 1 => y₂))
    (hMN : ∀ (x : M) (y : N), κM x = κN y →
      NbhdIso L R (fun _ : Fin 1 => x) (fun _ : Fin 1 => y))
    (hcnt : ∀ q : Q, min ({x : M | κM x = q}.ncard) t = min ({y : N | κN y = q}.ncard) t) :
    ThresholdHanf L R t M N := by
  refine ⟨min_ncard_nbhdIso_of_refinement κM κN hMM hMN hcnt, fun d => ?_⟩
  exact (min_ncard_nbhdIso_of_refinement κN κM hNN
    (fun y x h => (hMN x y h.symm).symm) (fun q => (hcnt q).symm) d).symm

/-- Radius-`R` singleton neighborhood equivalence on `M`, used for downward monotonicity. -/
private def nbhdSetoid [Nonempty M] (R : ℕ) : Setoid M where
  r x y := NbhdIso L R (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
  iseqv := ⟨fun _ => NbhdIso.refl _ _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Downward monotonicity of threshold Hanf equivalence in the radius. -/
theorem ThresholdHanf.mono [Finite M] [Finite N] [Nonempty M] [Nonempty N]
    {d R t : ℕ} (hdR : d ≤ R) (h : ThresholdHanf L R t M N) :
    ThresholdHanf L d t M N := by
  by_cases ht : t = 0
  · exact ⟨fun _ => by simp [ht], fun _ => by simp [ht]⟩
  let Q := Quotient (nbhdSetoid (L := L) (M := M) R)
  have : Finite Q := Quotient.finite _
  let κM : M → Q := Quotient.mk _
  have hmatch : ∀ y : N, ∃ x : M, NbhdIso L R (fun _ : Fin 1 => y) (fun _ : Fin 1 => x) := by
    intro y
    have hpos : 0 < ({y' : N | NbhdIso L R (fun _ : Fin 1 => y) (fun _ : Fin 1 => y')}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨y, NbhdIso.refl _ _⟩
    have hmin := h.2 y
    have hMpos : 0 < ({x : M | NbhdIso L R (fun _ : Fin 1 => y) (fun _ : Fin 1 => x)}).ncard := by
      omega
    exact (Set.ncard_pos (Set.toFinite _)).1 hMpos
  classical
  let κN : N → Q := fun y => Quotient.mk _ (hmatch y).choose
  refine ThresholdHanf.of_refinement κM κN ?_ ?_ ?_ ?_
  · intro x₁ x₂ hx
    exact (Quotient.exact hx).mono hdR
  · intro y₁ y₂ hy
    have h1 := (hmatch y₁).choose_spec
    have h2 := (hmatch y₂).choose_spec
    exact ((h1.trans (Quotient.exact hy)).trans h2.symm).mono hdR
  · intro x y hxy
    exact ((Quotient.exact hxy).trans (hmatch y).choose_spec.symm).mono hdR
  · intro q
    induction q using Quotient.inductionOn with
    | h c =>
      have hMset : {x : M | κM x = Quotient.mk _ c} =
          {x : M | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)} := by
        ext x
        exact ⟨fun hx => (Quotient.exact hx).symm, fun hx => Quotient.sound hx.symm⟩
      have hNset : {y : N | κN y = Quotient.mk _ c} =
          {y : N | NbhdIso L R (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)} := by
        ext y
        constructor
        · intro hy
          exact (Quotient.exact hy).symm.trans (hmatch y).choose_spec.symm
        · intro hy
          exact Quotient.sound ((hmatch y).choose_spec.symm.trans hy.symm)
      rw [hMset, hNset]
      exact h.1 c

/-! ### Threshold Hanf locality for Ehrenfeucht–Fraïssé games -/

private theorem ncard_ball_le_of_forall [Finite M] {k s B : ℕ} (a : Fin k → M)
    (hB : ∀ x : M, (ball L (fun _ : Fin 1 => x) s).ncard ≤ B) :
    (ball L a s).ncard ≤ k * B := by
  have hunion : ball L a s = ⋃ i : Fin k, ball L (fun _ : Fin 1 => a i) s := by
    ext x
    simp [mem_ball]
  rw [hunion]
  calc (⋃ i : Fin k, ball L (fun _ : Fin 1 => a i) s).ncard
      ≤ ∑ i : Fin k, (ball L (fun _ : Fin 1 => a i) s).ncard := by
        classical
        let _ := Fintype.ofFinite M
        have hEq : ∀ S : Set M, S.ncard = (Finset.univ.filter fun x => x ∈ S).card := fun S => by
          rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
        rw [hEq]
        simp_rw [hEq]
        have hsub : (Finset.univ.filter fun x => x ∈ ⋃ i : Fin k, ball L (fun _ : Fin 1 => a i) s) ⊆
            Finset.univ.biUnion fun i : Fin k =>
              Finset.univ.filter fun x => x ∈ ball L (fun _ : Fin 1 => a i) s := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_iUnion, true_and,
            Finset.mem_biUnion] at hx ⊢
          exact hx
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, B := Finset.sum_le_sum fun i _ => hB (a i)
    _ = k * B := by simp

/-- One forth move in the threshold-Hanf game: given a radius-`(3d + 1)` neighborhood isomorphism
between `k`-tuples `a` and `b`, threshold-`t` agreement at radius `d`, and a bound `k * B < t` on
the radius-`(2d + 1)` ball of `b`, every move `c : M` has a matching move `c' : N` extending the
neighborhood isomorphism at radius `d`. -/
private theorem threshold_step [Finite M] [Finite N] [Nonempty M]
    {k d B t : ℕ} {a : Fin k → M} {b : Fin k → N}
    (hB_N : ∀ y : N, (ball L (fun _ : Fin 1 => y) (2 * d + 1)).ncard ≤ B)
    (hkB : k * B < t)
    (hH : ThresholdHanf L d t M N)
    (hab : NbhdIso L (3 * d + 1) a b) (c : M) :
    ∃ c' : N, NbhdIso L d (Fin.snoc a c : Fin (k + 1) → M)
      (Fin.snoc b c' : Fin (k + 1) → N) := by
  obtain ⟨h, Hh⟩ := nbhdIso_iff.1 hab
  set S := ball L a (2 * d + 1)
  set T := ball L b (2 * d + 1)
  by_cases hc : c ∈ S
  · refine ⟨h c, ?_⟩
    have hr := Hh.restrict (x := (Fin.snoc a c : Fin (k + 1) → M)) (l := 2 * d + 1) (d := d)
      (Fin.lastCases (by simpa using hc) fun j => by
        simpa using ball_mono (by omega) (mem_ball_self a 0 j))
      (by omega)
    rw [Fin.comp_snoc, show h ∘ a = b from funext Hh.map_tuple] at hr
    exact hr.nbhdIso
  · set AM : Set M := {x : M | NbhdIso L d (fun _ : Fin 1 => c) (fun _ : Fin 1 => x)}
    set AN : Set N := {y : N | NbhdIso L d (fun _ : Fin 1 => c) (fun _ : Fin 1 => y)}
    have hST : IsNbhdIso L (2 * d + 1) a b h := Hh.mono (by omega)
    have hnbhd : ∀ x ∈ S, NbhdIso L d (fun _ : Fin 1 => x) (fun _ : Fin 1 => h x) := fun x hx =>
      (Hh.restrict (x := fun _ : Fin 1 => x) (l := 2 * d + 1) (fun _ => hx) (by omega)).nbhdIso
    have hST_bij : Set.BijOn h S T := hST.bijOn
    have hbij : Set.BijOn h (S ∩ AM) (T ∩ AN) := by
      simpa only [← Set.inter_assoc, Set.inter_self] using
        hST_bij.inter_mapsTo (s₂ := S ∩ AM) (t₂ := AN)
          (fun x hx => hx.2.trans (hnbhd x hx.1))
          (fun x hx => ⟨hx.1, hx.2.trans (hnbhd x hx.1).symm⟩)
    have hEqInt : (S ∩ AM).ncard = (T ∩ AN).ncard := hbij.ncard_eq
    have hcount := hH.1 c
    have hposDiff : 0 < (AN \ T).ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard AM S
      have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard AN T
      rw [Set.inter_comm AM S] at h1
      rw [Set.inter_comm AN T] at h2
      have hcMem : c ∈ AM \ S := ⟨NbhdIso.refl d _, hc⟩
      have hMdiff : 0 < (AM \ S).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨c, hcMem⟩
      have hTle : (T ∩ AN).ncard ≤ k * B :=
        (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans
          (ncard_ball_le_of_forall b hB_N)
      change min AM.ncard t = min AN.ncard t at hcount
      omega
    obtain ⟨c', hc'AN, hc'T⟩ := (Set.ncard_pos (Set.toFinite _)).1 hposDiff
    obtain ⟨h₂, H₂⟩ := nbhdIso_iff.1 hc'AN
    refine ⟨c', (Hh.mono (by omega)).snoc H₂
      (fun i => lt_of_not_ge fun h' => hc (mem_ball.2 ⟨i, h'⟩))
      (fun i => lt_of_not_ge fun h' => hc'T (mem_ball.2 ⟨i, h'⟩))⟩

/-- Threshold Hanf locality for the `m`-round game from `k`-tuples with `k + m ≤ n`. -/
private theorem ThresholdHanf.duplicatorWins_aux [Finite M] [Finite N] [Nonempty M] [Nonempty N]
    {n B t : ℕ}
    (hB_M : ∀ x : M, (ball L (fun _ : Fin 1 => x) (2 * ((3 ^ n - 1) / 2) + 1)).ncard ≤ B)
    (hB_N : ∀ y : N, (ball L (fun _ : Fin 1 => y) (2 * ((3 ^ n - 1) / 2) + 1)).ncard ≤ B)
    (hT : n * B < t)
    (hH : ThresholdHanf L ((3 ^ n - 1) / 2) t M N) :
    ∀ {m k : ℕ}, k + m ≤ n → ∀ {a : Fin k → M} {b : Fin k → N},
      NbhdIso L ((3 ^ m - 1) / 2) a b → DuplicatorWins L m a b
  | 0, _, _, _, _, hab => duplicatorWins_zero.2 hab.partialIso
  | m + 1, k, hmk, a, b, hab => by
    have hP := hab.partialIso
    rw [hanf_radius_succ] at hab
    set d := (3 ^ m - 1) / 2
    have hpow : 3 ^ m ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hdR : d ≤ (3 ^ n - 1) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1)
    have hBMd : ∀ x : M, (ball L (fun _ : Fin 1 => x) (2 * d + 1)).ncard ≤ B := fun x =>
      (Set.ncard_le_ncard (ball_mono (by omega)) (Set.toFinite _)).trans (hB_M x)
    have hBNd : ∀ y : N, (ball L (fun _ : Fin 1 => y) (2 * d + 1)).ncard ≤ B := fun y =>
      (Set.ncard_le_ncard (ball_mono (by omega)) (Set.toFinite _)).trans (hB_N y)
    have hkB : k * B < t := lt_of_le_of_lt (Nat.mul_le_mul_right B (by omega)) hT
    have hHd : ThresholdHanf L d t M N := hH.mono hdR
    refine duplicatorWins_succ.2 ⟨hP, fun c => ?_, fun c' => ?_⟩
    · obtain ⟨c', hc'⟩ := threshold_step hBNd hkB hHd hab c
      exact ⟨c', duplicatorWins_aux hB_M hB_N hT hH (by omega) hc'⟩
    · obtain ⟨c, hc⟩ := threshold_step hBMd hkB hHd.symm hab.symm c'
      exact ⟨c, duplicatorWins_aux hB_M hB_N hT hH (by omega) hc.symm⟩

/-- **Threshold Hanf locality for Ehrenfeucht–Fraïssé games**: if two finite nonempty structures
agree on nullary relations, have all radius-`(2 * R + 1)` single-point balls of size at most `B`
(where `R = (3 ^ n - 1) / 2`), and agree up to threshold `t > n * B` on all radius-`R` singleton
neighborhood counts, then Duplicator wins the `n`-round Ehrenfeucht–Fraïssé game. -/
theorem ThresholdHanf.duplicatorWins [Finite M] [Finite N] [Nonempty M] [Nonempty N]
    {n B t : ℕ}
    (hnull : ∀ R : L.Relations 0, RelMap R (Fin.elim0 : Fin 0 → M) ↔
      RelMap R (Fin.elim0 : Fin 0 → N))
    (hB_M : ∀ x : M, (ball L (fun _ : Fin 1 => x) (2 * ((3 ^ n - 1) / 2) + 1)).ncard ≤ B)
    (hB_N : ∀ y : N, (ball L (fun _ : Fin 1 => y) (2 * ((3 ^ n - 1) / 2) + 1)).ncard ≤ B)
    (hT : n * B < t)
    (hH : ThresholdHanf L ((3 ^ n - 1) / 2) t M N) :
    DuplicatorWins L n (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  have h0 : NbhdIso L ((3 ^ n - 1) / 2) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
    refine nbhdIso_iff.2 ⟨fun _ => Classical.arbitrary N, ⟨?_, fun i => Fin.elim0 i, ?_⟩⟩
    · have hbM : ball L (Fin.elim0 : Fin 0 → M) ((3 ^ n - 1) / 2) = ∅ := by
        ext x; simp [mem_ball]
      have hbN : ball L (Fin.elim0 : Fin 0 → N) ((3 ^ n - 1) / 2) = ∅ := by
        ext y; simp [mem_ball]
      rw [hbM, hbN]
      exact Set.bijOn_empty _
    · intro l R f hf
      cases l with
      | zero =>
        rw [Subsingleton.elim ((fun _ : M => Classical.arbitrary N) ∘ f) Fin.elim0,
          Subsingleton.elim f Fin.elim0]
        exact (hnull R).symm
      | succ l =>
        exfalso
        obtain ⟨i, -⟩ := mem_ball.1 (hf 0)
        exact Fin.elim0 i
  exact hH.duplicatorWins_aux hB_M hB_N hT (by omega) h0

/-- **Threshold Hanf locality for sentences**: under the hypotheses of
`ThresholdHanf.duplicatorWins`, two finite nonempty structures over a relational language satisfy
the same first-order sentences of quantifier rank at most `n`. -/
theorem ThresholdHanf.realize_sentence_iff [L.IsRelational] [Finite M] [Finite N]
    [Nonempty M] [Nonempty N] {n B t : ℕ}
    (hnull : ∀ R : L.Relations 0, RelMap R (Fin.elim0 : Fin 0 → M) ↔
      RelMap R (Fin.elim0 : Fin 0 → N))
    (hB_M : ∀ x : M, (ball L (fun _ : Fin 1 => x) (2 * ((3 ^ n - 1) / 2) + 1)).ncard ≤ B)
    (hB_N : ∀ y : N, (ball L (fun _ : Fin 1 => y) (2 * ((3 ^ n - 1) / 2) + 1)).ncard ≤ B)
    (hT : n * B < t)
    (hH : ThresholdHanf L ((3 ^ n - 1) / 2) t M N)
    {φ : L.Sentence} (hφ : quantifierRank φ ≤ n) :
    M ⊨ φ ↔ N ⊨ φ :=
  (hH.duplicatorWins hnull hB_M hB_N hT).realize_iff hφ

end Cslib.Logic.FO.Locality
