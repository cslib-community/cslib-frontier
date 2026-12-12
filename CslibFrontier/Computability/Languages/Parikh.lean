/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Finsupp.Multiset

/-!
# Parikh images of regular languages

The Parikh vector of a word records the number of occurrences of each letter. The Parikh image
of a regular expression is semilinear: union, concatenation and Kleene star correspond to union,
pointwise addition and additive submonoid closure on the images. Over a finite alphabet,
Kleene’s theorem gives the same conclusion for every regular language. Conversely, every
semilinear set of count vectors over a finite alphabet is the Parikh image of a regular language.
-/

public section

namespace Cslib.Language

open scoped Computability Pointwise

variable {α : Type*} [DecidableEq α]

/-- The Parikh vector of a word has one coordinate for the count of each letter. -/
def parikh (w : List α) : α → ℕ := fun a => w.count a

@[simp]
theorem parikh_apply (w : List α) (a : α) : parikh w a = w.count a := by
  unfold parikh
  rfl

@[simp]
theorem parikh_nil : parikh ([] : List α) = 0 := by
  ext a
  simp

@[simp]
theorem parikh_append (u v : List α) : parikh (u ++ v) = parikh u + parikh v := by
  ext a
  simp

private theorem parikh_image_mul (L K : Language α) :
    parikh '' (L * K : Language α) = parikh '' L + parikh '' K :=
  Set.image_image2_distrib (fun u v => parikh_append u v)

private theorem parikh_image_kstar (L : Language α) :
    parikh '' (L∗ : Language α) = AddSubmonoid.closure (parikh '' L) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ws, rfl, hws⟩ := _root_.Language.mem_kstar.mp hw
    clear hw
    change parikh ws.flatten ∈ AddSubmonoid.closure (parikh '' L)
    induction ws with
    | nil => simpa only [List.flatten_nil, parikh_nil] using
        (AddSubmonoid.closure (parikh '' L)).zero_mem
    | cons w ws ih =>
      rw [List.flatten_cons, parikh_append]
      exact add_mem (AddSubmonoid.subset_closure ⟨w, hws w (List.mem_cons_self ..), rfl⟩)
        (ih fun u hu => hws u (List.mem_cons_of_mem _ hu))
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem _ hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨w, le_kstar (a := L) hw, rfl⟩
    | zero => exact ⟨[], _root_.Language.nil_mem_kstar L, parikh_nil⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨u ++ v, (kstar_mul_kstar L).le (_root_.Language.append_mem_mul hu hv),
        parikh_append u v⟩

/-- The language of a regular expression has a semilinear Parikh image. -/
theorem isSemilinearSet_parikh_matches (r : RegularExpression α) :
    IsSemilinearSet (parikh '' r.matches') := by
  induction r with
  | zero => simpa only [RegularExpression.zero_def, RegularExpression.matches'_zero,
      _root_.Language.zero_def, Set.image_empty] using (IsSemilinearSet.empty (M := α → ℕ))
  | epsilon => simpa only [RegularExpression.one_def, RegularExpression.matches'_epsilon,
      _root_.Language.one_def, Set.image_singleton] using IsSemilinearSet.singleton (parikh [])
  | char a =>
    change IsSemilinearSet (parikh '' ({[a]} : Set (List α)))
    rw [Set.image_singleton]
    exact IsSemilinearSet.singleton _
  | plus r s hr hs =>
    exact (Set.image_union parikh (r.matches' : Set _) (s.matches' : Set _)).symm ▸ hr.union hs
  | comp r s hr hs =>
    simpa only [RegularExpression.comp_def, RegularExpression.matches'_mul,
      parikh_image_mul] using hr.add hs
  | star r hr => simpa only [RegularExpression.matches'_star, parikh_image_kstar] using hr.closure

/-- The Parikh image of a regular language over a finite alphabet is semilinear. -/
theorem IsRegular.isSemilinearSet_parikh [Finite α] {L : Language α} (h : L.IsRegular) :
    IsSemilinearSet (parikh '' L) := by
  obtain ⟨r, rfl⟩ := IsRegular.iff_regex.mp h
  exact isSemilinearSet_parikh_matches r

private theorem parikh_surjective [Finite α] : Function.Surjective (parikh : List α → α → ℕ) := by
  intro v
  let f := Finsupp.equivFunOnFinite.symm v
  refine ⟨f.toMultiset.toList, funext fun a => ?_⟩
  simp only [parikh_apply, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  exact congrFun (Finsupp.coe_equivFunOnFinite_symm v) a

private theorem exists_regular_parikh_eq_of_isLinearSet [Finite α] {s : Set (α → ℕ)}
    (hs : IsLinearSet s) : ∃ L : Language α, L.IsRegular ∧ parikh '' L = s := by
  obtain ⟨base, periods, hfinite, rfl⟩ := hs
  obtain ⟨w, hw⟩ := parikh_surjective base
  let repr := Function.surjInv (parikh_surjective (α := α))
  have hrepr : Function.RightInverse repr parikh := Function.rightInverse_surjInv _
  have himage : parikh '' (repr '' periods) = periods := by
    rw [Set.image_image]
    change (parikh ∘ repr) '' periods = periods
    rw [hrepr.comp_eq_id, Set.image_id]
  let P : Language α := repr '' periods
  let W : Language α := {w}
  refine ⟨W * P∗, IsRegular.mul (IsRegular.of_finite (Set.finite_singleton w))
    (IsRegular.kstar (IsRegular.of_finite (hfinite.image repr))), ?_⟩
  rw [parikh_image_mul, parikh_image_kstar, show parikh '' P = periods from himage]
  change parikh '' ({w} : Set (List α)) + _ = _
  rw [Set.image_singleton, hw]
  exact Set.singleton_add

/-- Over a finite alphabet, every semilinear set of vectors is the Parikh image of a regular
language. -/
theorem exists_regular_parikh_eq [Finite α] {s : Set (α → ℕ)} (hs : IsSemilinearSet s) :
    ∃ L : Language α, L.IsRegular ∧ parikh '' L = s := by
  obtain ⟨S, hfinite, hlinear, rfl⟩ := hs
  induction S, hfinite using Set.Finite.induction_on with
  | empty => exact ⟨0, IsRegular.zero, by simp [_root_.Language.zero_def]⟩
  | @insert s S _ _ ih =>
    obtain ⟨L, hL, heqL⟩ := exists_regular_parikh_eq_of_isLinearSet (hlinear s (Set.mem_insert _ _))
    obtain ⟨K, hK, heqK⟩ := ih (fun t ht => hlinear t (Set.mem_insert_of_mem _ ht))
    refine ⟨L + K, hL.add hK, ?_⟩
    exact (Set.image_union parikh (L : Set _) (K : Set _)).trans (by
      rw [heqL, heqK, Set.sUnion_insert])

end Cslib.Language
