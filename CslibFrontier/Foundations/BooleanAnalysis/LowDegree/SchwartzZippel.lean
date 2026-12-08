/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# All-ring Boolean Schwartz–Zippel lemma

Over *every* commutative ring `R` — with no field or integral-domain hypothesis — any nonzero
function `f ∈ BitString.lowDegree R ι d` on the Boolean cube `ι → Bool` is nonzero on at least
`2 ^ (Fintype.card ι - d)` points (`Cslib.BitString.card_ne_zero_ge_of_mem_lowDegree`).

The proof expands `f` in the monomial basis via the subset Möbius transform
(`CslibFrontier.Foundations.BooleanAnalysis.Mobius`), picks a set `S⋆` of maximum cardinality with
nonzero Möbius coefficient `c S⋆ ≠ 0` (so `#S⋆ ≤ d`), and shifts by every subset `Y` disjoint from
`S⋆`: by maximality of `S⋆`, the subset Möbius transform of `T ↦ f (1_{T ∪ Y})` at `S⋆` equals
`c S⋆ ≠ 0`, yielding at least one nonzero evaluation `T ∪ Y` for each of the
`2 ^ (Fintype.card ι - #S⋆)` choices of `Y`.

Compare `Cslib.BitString.two_pow_card_le_two_pow_mul_card_ne_zero` in
`CslibFrontier.Foundations.BooleanAnalysis.FourierDegree`, which establishes the real-valued cube
Schwartz–Zippel bound via Fourier differentiation.

## Main results

* `Cslib.BitString.card_ne_zero_ge_of_mem_lowDegree`: all-ring Boolean Schwartz–Zippel lemma
  (`2 ^ (Fintype.card ι - d) ≤ #{x | f x ≠ 0}` for any nonzero `f ∈ lowDegree R ι d`).
-/

public section

namespace Cslib.BitString

open Finset

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Shifting a set function by a disjoint set `Y` sums its subset Möbius transform over all
extensions `S ∪ Z` with `Z ⊆ Y`. -/
private theorem subsetMobius_union {M : Type*} [AddCommGroup M] [DecidableEq ι]
    (g : Finset ι → M) :
    ∀ (Y S : Finset ι), Disjoint Y S →
      subsetMobius (fun T => g (T ∪ Y)) S = ∑ Z ∈ Y.powerset, subsetMobius g (S ∪ Z) := by
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro S _
    simp
  | @insert y Y hyY ih =>
    intro S hdisj
    have hyS : y ∉ S := Finset.disjoint_left.mp hdisj (mem_insert_self y Y)
    have hdisjY : Disjoint Y S :=
      Finset.disjoint_of_subset_left (subset_insert y Y) hdisj
    have hdisjYS : Disjoint Y (insert y S) :=
      Finset.disjoint_insert_right.mpr ⟨hyY, hdisjY⟩
    have hstep :
        subsetMobius (fun T => g (T ∪ insert y Y)) S =
          subsetMobius (fun T => g (T ∪ Y)) (insert y S) +
            subsetMobius (fun T => g (T ∪ Y)) S := by
      have hsub := subsetMobius_insert (fun T => g (T ∪ Y)) hyS
      rw [subsetMobius_sub] at hsub
      have hfun : (fun T => g (insert y T ∪ Y)) = (fun T => g (T ∪ insert y Y)) := by
        funext T
        rw [insert_union, union_insert]
      rw [hfun] at hsub
      exact eq_add_of_sub_eq hsub.symm
    rw [hstep, ih (insert y S) hdisjYS, ih S hdisjY, Finset.sum_powerset_insert hyY, add_comm]
    congr 1
    exact sum_congr rfl fun Z _ => by rw [insert_union, union_insert]

/-- **All-ring Boolean Schwartz–Zippel lemma:** over *every* commutative ring `R` (with no field
or integral-domain hypothesis), any function `f ∈ BitString.lowDegree R ι d` that is nonzero at
some point of the Boolean cube `ι → Bool` is nonzero on at least `2 ^ (Fintype.card ι - d)`
points. -/
theorem card_ne_zero_ge_of_mem_lowDegree [Fintype ι] {d : ℕ} {f : (ι → Bool) → R}
    (hf : f ∈ lowDegree R ι d) (hne : ∃ x, f x ≠ 0) :
    open Classical in
    2 ^ (Fintype.card ι - d) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
  classical
  let g : Finset ι → R := fun A => f fun i => decide (i ∈ A)
  let c : Finset ι → R := subsetMobius g
  have hsupp_ne : (univ.filter fun S : Finset ι => c S ≠ 0).Nonempty := by
    by_contra h
    obtain ⟨x, hx⟩ := hne
    have h0 : f = 0 := eq_zero_of_subsetMobius_eq_zero fun S => by
      by_contra hS
      exact h ⟨S, mem_filter.2 ⟨mem_univ _, hS⟩⟩
    exact hx (congrFun h0 x)
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ :=
    Finset.exists_max_image (univ.filter fun S : Finset ι => c S ≠ 0) Finset.card hsupp_ne
  have hcSstar : c Sstar ≠ 0 := (mem_filter.1 hSstar_mem).2
  have hSstar_le_d : #Sstar ≤ d := by
    by_contra hlt
    exact hcSstar (subsetMobius_eq_zero_of_mem_lowDegree hf (Nat.lt_of_not_ge hlt))
  have hexists_T : ∀ Y ∈ (univ \ Sstar).powerset,
      ∃ T ∈ Sstar.powerset, g (T ∪ Y) ≠ 0 := by
    intro Y hY
    have hdisj : Disjoint Y Sstar :=
      Finset.disjoint_of_subset_left (mem_powerset.1 hY) sdiff_disjoint
    have hmob : subsetMobius (fun T => g (T ∪ Y)) Sstar = c Sstar := by
      rw [subsetMobius_union g Y Sstar hdisj,
        Finset.sum_eq_single ∅ (fun Z hZ hZne => ?_) (by simp)]
      · simp [c]
      · by_contra hne0
        have hdisjZ : Disjoint Sstar Z :=
          (Finset.disjoint_of_subset_left (mem_powerset.1 hZ) hdisj).symm
        have hlt : #Sstar < #(Sstar ∪ Z) := by
          rw [card_union_of_disjoint hdisjZ]
          exact Nat.lt_add_of_pos_right (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hZne))
        have hle := hSstar_max (Sstar ∪ Z) (mem_filter.2 ⟨mem_univ _, hne0⟩)
        omega
    by_contra hall
    push Not at hall
    apply hcSstar
    rw [← hmob, subsetMobius]
    exact Finset.sum_eq_zero fun T hT => by rw [hall T hT, smul_zero]
  choose witnessT hwT_mem hwT_ne using hexists_T
  have hcard_le :
      #((univ \ Sstar).powerset) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
    refine Finset.card_le_card_of_injOn (fun Y => if h : Y ∈ (univ \ Sstar).powerset
        then fun i => decide (i ∈ witnessT Y h ∪ Y) else fun _ => false) ?_ ?_
    · intro Y hY
      have hY' : Y ∈ (univ \ Sstar).powerset := hY
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, dite_eq_left hY']
      exact hwT_ne Y hY'
    · intro Y₁ hY₁ Y₂ hY₂ heq
      have hY₁' : Y₁ ∈ (univ \ Sstar).powerset := hY₁
      have hY₂' : Y₂ ∈ (univ \ Sstar).powerset := hY₂
      simp only [dite_eq_left hY₁', dite_eq_left hY₂'] at heq
      have hT₁ : witnessT Y₁ hY₁' ⊆ Sstar := mem_powerset.1 (hwT_mem Y₁ hY₁')
      have hT₂ : witnessT Y₂ hY₂' ⊆ Sstar := mem_powerset.1 (hwT_mem Y₂ hY₂')
      have hdisj₁ : Disjoint Y₁ Sstar :=
        Finset.disjoint_of_subset_left (mem_powerset.1 hY₁') sdiff_disjoint
      have hdisj₂ : Disjoint Y₂ Sstar :=
        Finset.disjoint_of_subset_left (mem_powerset.1 hY₂') sdiff_disjoint
      ext i
      have hi := congrFun heq i
      simp only [decide_eq_decide, mem_union] at hi
      exact ⟨fun h1 => (hi.1 (Or.inr h1)).resolve_left
          (fun ht => Finset.disjoint_left.1 hdisj₁ h1 (hT₂ ht)),
        fun h2 => (hi.2 (Or.inr h2)).resolve_left
          (fun ht => Finset.disjoint_left.1 hdisj₂ h2 (hT₁ ht))⟩
  have hpow : #((univ \ Sstar).powerset) = 2 ^ (Fintype.card ι - #Sstar) := by
    rw [Finset.card_powerset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  exact (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_left hSstar_le_d _)).trans
    (hpow ▸ hcard_le)

end Cslib.BitString
