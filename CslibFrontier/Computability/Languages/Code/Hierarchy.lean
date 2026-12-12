/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Hierarchy of Variable-Length Word Codes and Online Prefix Decoding

This module develops the classical hierarchy of variable-length code classes from
[JurgensenKonstantinidis1997] (Handbook of Formal Languages, Vol. 1, Ch. 8) and
[BerstelPerrin1985], reusing Mathlib's `InformationTheory.IsPrefixFree` and
`InformationTheory.IsUniquelyDecodable` directly without parallel predicates:

```
  uniform (constant length ≥ 1)
        ⊂ hypercodes (IsHypercode)
        ⊂ infix-free (IsInfixFree) ∩ outfix-free (IsOutfixFree)
        ⊂ infix-free, outfix-free (incomparable)
        ⊂ biprefix (IsBiprefix = IsPrefixFree ∧ IsSuffixFree)
        ⊂ prefix-free (IsPrefixFree), suffix-free (IsSuffixFree)
        ⊂ uniquely decodable codes (IsUniquelyDecodable)
```

Every inclusion and every strictness / incomparability separation is formally proved, together
with reversal duality (`Language.reverse`), prefix-code composition along prefix-free language
homomorphisms, decidability of suffix-freeness on finite codes, and a
verified computable left-to-right online decoder `prefixDecode` for finite prefix codes.

## Main definitions

* `Cslib.Language.IsSuffixFree`: no codeword is a proper suffix of another.
* `Cslib.Language.IsBiprefix`: both prefix-free and suffix-free.
* `Cslib.Language.IsInfixFree`: no codeword is a proper contiguous factor (infix) of another.
* `Cslib.Language.IsOutfix`, `Cslib.Language.IsOutfixFree`: outfix relation and outfix-free codes.
* `Cslib.Language.IsHypercode`: no codeword is a proper scattered subword (`List.Sublist`) of
  another.
* `Cslib.Language.prefixSplit?`, `Cslib.Language.prefixDecode`: computable greedy left-to-right
  splitter and online decoder for finite prefix codes.

## Main results

* `Cslib.Language.isSuffixFree_iff_isPrefixFree_reverse`,
  `Cslib.Language.IsSuffixFree.isUniquelyDecodable`: reversal duality and unique decodability of
  suffix codes.
* `Cslib.Language.IsInfixFree.isBiprefix`, `Cslib.Language.IsOutfixFree.isBiprefix`,
  `Cslib.Language.IsHypercode.isInfixFree`, `Cslib.Language.IsHypercode.isOutfixFree`,
  `Cslib.Language.isHypercode_of_length_eq`: hierarchy inclusions.
* `Cslib.Language.isPrefixFree_image_languageHom`: prefix-code composition.
* `Cslib.Language.exists_isHypercode_not_uniform`,
  `Cslib.Language.exists_isInfixFree_isOutfixFree_not_isHypercode`,
  `Cslib.Language.exists_isInfixFree_not_isOutfixFree`,
  `Cslib.Language.exists_isOutfixFree_not_isInfixFree`,
  `Cslib.Language.exists_isPrefixFree_not_isSuffixFree`,
  `Cslib.Language.exists_isSuffixFree_not_isPrefixFree`,
  `Cslib.Language.exists_isUniquelyDecodable_not_isPrefixFree_not_isSuffixFree`,
  `Cslib.Language.exists_not_isUniquelyDecodable_of_nil_notMem`: strictness and incomparability
  witnesses across the full hierarchy.
* `Cslib.Language.decidableIsSuffixFree`: computable decidability of suffix-freeness for finite
  codebooks.
* `Cslib.Language.prefixDecode_flatten`, `Cslib.Language.prefixDecode_eq_some_iff`,
  `Cslib.Language.mem_submonoidOfLanguage_iff_prefixDecode_isSome`: exact correctness of online
  prefix decoding.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
* [J. Berstel, D. Perrin, *Theory of Codes*][BerstelPerrin1985], 1985.
-/

public section

open scoped Computability

namespace Cslib.Language

open InformationTheory

section CodeClasses

variable {α β : Type*} {C D : Set (List α)}

/-- A set of words is *suffix-free* if no word in the set is a proper suffix of another. -/
@[expose] def IsSuffixFree (C : Set (List α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x <:+ y → x = y

/-- A set of words is *biprefix* if it is both prefix-free and suffix-free. -/
@[expose] def IsBiprefix (C : Set (List α)) : Prop :=
  IsPrefixFree C ∧ IsSuffixFree C

/-- A set of words is *infix-free* if no word in the set is a proper contiguous factor of
another. -/
@[expose] def IsInfixFree (C : Set (List α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x <:+: y → x = y

/-- A word `x` is an *outfix* of `y` if `y` is obtained from `x` by inserting a contiguous factor
inside `x`, i.e., `x = u ++ w` and `y = u ++ v ++ w`. -/
@[expose] def IsOutfix (x y : List α) : Prop :=
  ∃ u v w : List α, x = u ++ w ∧ y = u ++ v ++ w

/-- A set of words is *outfix-free* if no word in the set is a proper outfix of another. -/
@[expose] def IsOutfixFree (C : Set (List α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, IsOutfix x y → x = y

/-- A set of words is a *hypercode* (subword-free) if no word in the set is a proper scattered
subword (`List.Sublist`) of another. -/
@[expose] def IsHypercode (C : Set (List α)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, List.Sublist x y → x = y

/-- Any subset of a suffix-free set is suffix-free. -/
theorem IsSuffixFree.anti (hC : IsSuffixFree C) (hDC : D ⊆ C) : IsSuffixFree D :=
  fun _ hx _ hy => hC _ (hDC hx) _ (hDC hy)

/-- Suffix-freeness is dual to prefix-freeness under language reversal. -/
theorem isSuffixFree_iff_isPrefixFree_reverse (C : _root_.Language α) :
    IsSuffixFree C ↔ IsPrefixFree C.reverse := by
  constructor
  · intro hC x hx y hy hpref
    have hsuf : x.reverse <:+ y.reverse := List.reverse_prefix.mp (by simpa using hpref)
    exact List.reverse_injective (hC _ hx _ hy hsuf)
  · intro hC x hx y hy hsuf
    have hpref : x.reverse <+: y.reverse := List.reverse_prefix.mpr hsuf
    have hx' : x.reverse ∈ C.reverse := by
      rw [_root_.Language.mem_reverse, List.reverse_reverse]
      exact hx
    have hy' : y.reverse ∈ C.reverse := by
      rw [_root_.Language.mem_reverse, List.reverse_reverse]
      exact hy
    exact List.reverse_injective (hC _ hx' _ hy' hpref)

/-- Every suffix-free set not containing the empty word is uniquely decodable. -/
theorem IsSuffixFree.isUniquelyDecodable (hC : IsSuffixFree C) (hε : [] ∉ C) :
    IsUniquelyDecodable C := by
  let L : _root_.Language α := C
  have hpref : IsPrefixFree L.reverse := (isSuffixFree_iff_isPrefixFree_reverse L).mp hC
  have hε' : [] ∉ L.reverse := fun h => hε (_root_.Language.mem_reverse.mp h)
  exact (isUniquelyDecodable_reverse_iff L).mp (hpref.isUniquelyDecodable hε')

/-- Biprefixness is invariant under language reversal. -/
theorem isBiprefix_reverse_iff (C : _root_.Language α) :
    IsBiprefix C.reverse ↔ IsBiprefix C := by
  have h1 : IsPrefixFree C.reverse ↔ IsSuffixFree C :=
    (isSuffixFree_iff_isPrefixFree_reverse C).symm
  have h2 : IsSuffixFree C.reverse ↔ IsPrefixFree C := by
    simpa [_root_.Language.reverse_reverse] using isSuffixFree_iff_isPrefixFree_reverse C.reverse
  simp only [IsBiprefix, h1, h2, and_comm]

/-- Every biprefix set not containing the empty word is uniquely decodable. -/
theorem IsBiprefix.isUniquelyDecodable (hC : IsBiprefix C) (hε : [] ∉ C) :
    IsUniquelyDecodable C :=
  hC.1.isUniquelyDecodable hε

/-- Every infix-free set is biprefix. -/
theorem IsInfixFree.isBiprefix (hC : IsInfixFree C) : IsBiprefix C :=
  ⟨fun x hx y hy hpref => hC x hx y hy hpref.isInfix,
   fun x hx y hy hsuf => hC x hx y hy hsuf.isInfix⟩

/-- Every infix-free set not containing the empty word is uniquely decodable. -/
theorem IsInfixFree.isUniquelyDecodable (hC : IsInfixFree C) (hε : [] ∉ C) :
    IsUniquelyDecodable C :=
  hC.isBiprefix.isUniquelyDecodable hε

/-- Infix-freeness is invariant under language reversal. -/
theorem isInfixFree_reverse_iff (C : _root_.Language α) :
    IsInfixFree C.reverse ↔ IsInfixFree C := by
  constructor
  · intro hC x hx y hy hinf
    have hinf' : x.reverse <:+: y.reverse := List.reverse_infix.mpr hinf
    have hx' : x.reverse ∈ C.reverse := by
      rw [_root_.Language.mem_reverse, List.reverse_reverse]
      exact hx
    have hy' : y.reverse ∈ C.reverse := by
      rw [_root_.Language.mem_reverse, List.reverse_reverse]
      exact hy
    exact List.reverse_injective (hC _ hx' _ hy' hinf')
  · intro hC x hx y hy hinf
    have hinf' : x.reverse <:+: y.reverse := List.reverse_infix.mpr hinf
    exact List.reverse_injective (hC _ hx _ hy hinf')

/-- Every prefix is an outfix. -/
theorem isOutfix_of_prefix {x y : List α} (h : x <+: y) : IsOutfix x y := by
  rcases h with ⟨v, rfl⟩
  exact ⟨x, v, [], by simp, by simp⟩

/-- Every suffix is an outfix. -/
theorem isOutfix_of_suffix {x y : List α} (h : x <:+ y) : IsOutfix x y := by
  rcases h with ⟨v, rfl⟩
  exact ⟨[], v, x, by simp, by simp⟩

/-- Every outfix is a scattered subword (`List.Sublist`). -/
theorem IsOutfix.sublist {x y : List α} (h : IsOutfix x y) : List.Sublist x y := by
  rcases h with ⟨u, v, w, rfl, rfl⟩
  rw [List.append_assoc]
  exact List.Sublist.append (List.Sublist.refl u) (List.sublist_append_right v w)

/-- Every outfix-free set is biprefix. -/
theorem IsOutfixFree.isBiprefix (hC : IsOutfixFree C) : IsBiprefix C :=
  ⟨fun x hx y hy hpref => hC x hx y hy (isOutfix_of_prefix hpref),
   fun x hx y hy hsuf => hC x hx y hy (isOutfix_of_suffix hsuf)⟩

/-- Every outfix-free set not containing the empty word is uniquely decodable. -/
theorem IsOutfixFree.isUniquelyDecodable (hC : IsOutfixFree C) (hε : [] ∉ C) :
    IsUniquelyDecodable C :=
  hC.isBiprefix.isUniquelyDecodable hε

/-- Outfix-freeness is invariant under language reversal. -/
theorem isOutfixFree_reverse_iff (C : _root_.Language α) :
    IsOutfixFree C.reverse ↔ IsOutfixFree C := by
  have hrev : ∀ {x y : List α}, IsOutfix x y → IsOutfix x.reverse y.reverse := by
    rintro x y ⟨u, v, w, rfl, rfl⟩
    refine ⟨w.reverse, v.reverse, u.reverse, by simp, ?_⟩
    simp [List.append_assoc]
  constructor
  · intro hC x hx y hy hout
    have hx' : x.reverse ∈ C.reverse := by
      rw [_root_.Language.mem_reverse, List.reverse_reverse]
      exact hx
    have hy' : y.reverse ∈ C.reverse := by
      rw [_root_.Language.mem_reverse, List.reverse_reverse]
      exact hy
    exact List.reverse_injective (hC _ hx' _ hy' (hrev hout))
  · intro hC x hx y hy hout
    exact List.reverse_injective (hC _ hx _ hy (hrev hout))

/-- Every hypercode is infix-free. -/
theorem IsHypercode.isInfixFree (hC : IsHypercode C) : IsInfixFree C :=
  fun x hx y hy hinf => hC x hx y hy hinf.sublist

/-- Every hypercode is outfix-free. -/
theorem IsHypercode.isOutfixFree (hC : IsHypercode C) : IsOutfixFree C :=
  fun x hx y hy hout => hC x hx y hy hout.sublist

/-- Every hypercode not containing the empty word is uniquely decodable. -/
theorem IsHypercode.isUniquelyDecodable (hC : IsHypercode C) (hε : [] ∉ C) :
    IsUniquelyDecodable C :=
  hC.isInfixFree.isUniquelyDecodable hε

/-- Every uniform (fixed-length) set of words is a hypercode (hence infix-free, outfix-free,
biprefix, prefix-free, and suffix-free). -/
theorem isHypercode_of_length_eq {n : ℕ} (hC : ∀ w ∈ C, w.length = n) : IsHypercode C := by
  intro x hx y hy hsub
  exact hsub.eq_of_length ((hC x hx).trans (hC y hy).symm)

/-- Every uniform (fixed-length) code of positive word length `n > 0` is uniquely decodable. -/
theorem isUniquelyDecodable_of_length_eq {n : ℕ} (hn : 0 < n) (hC : ∀ w ∈ C, w.length = n) :
    IsUniquelyDecodable C :=
  (isHypercode_of_length_eq hC).isUniquelyDecodable fun hε => by
    have := hC [] hε
    simp only [List.length_nil] at this
    omega

/-- Prefix-code composition: if `C` is prefix-free and `h : Language.Hom α β` maps distinct letters
to distinct nonempty words forming a prefix-free code, then `h '' C` is prefix-free. -/
theorem isPrefixFree_image_languageHom {C : Set (List α)} (hC : IsPrefixFree C)
    {h : _root_.Language.Hom α β}
    (hinj : Function.Injective fun a => h [a])
    (hpf : IsPrefixFree (Set.range fun a => h [a]))
    (hε : [] ∉ Set.range fun a => h [a]) :
    IsPrefixFree (h '' C) := by
  have hpref : ∀ x y : List α, h x <+: h y → x <+: y := by
    intro x
    induction x with
    | nil => intro y _; exact List.nil_prefix
    | cons a xs ih =>
      intro y hp
      cases y with
      | nil =>
        rcases hp with ⟨t, ht⟩
        rw [_root_.Language.Hom.map_cons, _root_.Language.Hom.map_nil, List.append_assoc] at ht
        have ha : h [a] = [] := (List.append_eq_nil_iff.mp ht).1
        exact absurd ⟨a, ha⟩ hε
      | cons b ys =>
        rcases hp with ⟨t, ht⟩
        rw [_root_.Language.Hom.map_cons h a xs, _root_.Language.Hom.map_cons h b ys,
          List.append_assoc] at ht
        have hab_eq : h [a] = h [b] := by
          rcases List.append_eq_append_iff.mp ht with ⟨r, hrb, _⟩ | ⟨r, hra, _⟩
          · exact hpf _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨r, hrb.symm⟩
          · exact (hpf _ ⟨b, rfl⟩ _ ⟨a, rfl⟩ ⟨r, hra.symm⟩).symm
        obtain rfl : a = b := hinj hab_eq
        have htail : h xs <+: h ys := ⟨t, List.append_cancel_left ht⟩
        exact List.cons_prefix_cons.mpr ⟨rfl, ih ys htail⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hp
  exact congrArg h (hC x hx y hy (hpref x y hp))

end CodeClasses

section StrictSeparations

/-- Strictness: there exists a binary hypercode (not containing `[]`) that is not uniform. -/
theorem exists_isHypercode_not_uniform :
    ∃ C : Set (List Bool),
      IsHypercode C ∧ [] ∉ C ∧ ¬ ∃ n : ℕ, ∀ w ∈ C, w.length = n := by
  refine ⟨{[false], [true, true]}, ?_, by decide, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) hsub
    · rfl
    · cases hsub with
      | cons _ hsub' =>
        cases hsub' with
        | cons _ hsub'' => cases hsub''
    · have hlen := hsub.length_le
      simp at hlen
    · rfl
  · rintro ⟨n, hn⟩
    have h1 := hn [false] (by simp)
    have h2 := hn [true, true] (by simp)
    simp at h1 h2
    omega

/-- Strictness: there exists a binary code that is both infix-free and outfix-free, yet not a
hypercode (`{[0,0,1,1], [0,1,0,1,0,1]}`). -/
theorem exists_isInfixFree_isOutfixFree_not_isHypercode :
    ∃ C : Set (List Bool),
      IsInfixFree C ∧ IsOutfixFree C ∧ [] ∉ C ∧ ¬ IsHypercode C := by
  let x : List Bool := [false, false, true, true]
  let y : List Bool := [false, true, false, true, false, true]
  refine ⟨{x, y}, ?_, ?_, by decide, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) hinf
    · rfl
    · exact absurd (by decide : ¬ x <:+: y) (not_not.mpr hinf)
    · have hlen := hinf.length_le
      simp [x, y] at hlen
    · rfl
  · rintro a (rfl | rfl) b (rfl | rfl) ⟨u, v, w, h1, h2⟩
    · rfl
    · exfalso
      have hsub : ∀ p q : List Bool, p ++ q = x → ¬ (p <+: y ∧ q <:+ y) := by
        intro p q hpq ⟨hp, hq⟩
        cases p with
        | nil =>
          simp only [List.nil_append] at hpq
          subst hpq
          exact absurd hq (by decide)
        | cons b₁ p₁ =>
          cases p₁ with
          | nil =>
            rcases List.cons.inj hpq with ⟨rfl, rfl⟩
            exact absurd hq (by decide)
          | cons b₂ p₂ =>
            rcases List.cons.inj hpq with ⟨rfl, htail⟩
            rcases List.cons.inj htail with ⟨rfl, _⟩
            have hp2 : [false, false] <+: y := (List.prefix_append [false, false] p₂).trans hp
            exact absurd hp2 (by decide)
      exact hsub u w h1.symm ⟨⟨v ++ w, by rw [← List.append_assoc, ← h2]⟩,
        ⟨u ++ v, h2.symm⟩⟩
    · have hlen : y.length ≤ x.length := by
        rw [h1, h2]
        simp only [List.length_append]
        omega
      simp [x, y] at hlen
    · rfl
  · intro hhyp
    have hsub : List.Sublist x y := by
      dsimp [x, y]
      exact List.Sublist.cons_cons false
        (List.Sublist.cons true
          (List.Sublist.cons_cons false
            (List.Sublist.cons_cons true
              (List.Sublist.cons false (List.Sublist.cons_cons true List.Sublist.slnil)))))
    have hxy : x = y := hhyp x (by simp) y (by simp) hsub
    exact absurd hxy (by decide)

/-- Incomparability: there exists a binary infix-free code that is not outfix-free
(`{[0,0], [0,1,0]}`). -/
theorem exists_isInfixFree_not_isOutfixFree :
    ∃ C : Set (List Bool), IsInfixFree C ∧ [] ∉ C ∧ ¬ IsOutfixFree C := by
  refine ⟨{[false, false], [false, true, false]}, ?_, by decide, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) hinf
    · rfl
    · exact absurd hinf (by decide)
    · have hlen := hinf.length_le
      simp at hlen
    · rfl
  · intro hout
    have heq : [false, false] = [false, true, false] :=
      hout _ (by simp) _ (by simp) ⟨[false], [true], [false], rfl, rfl⟩
    exact absurd heq (by decide)

/-- Incomparability: there exists a binary outfix-free code that is not infix-free
(`{[1], [0,1,0]}`). -/
theorem exists_isOutfixFree_not_isInfixFree :
    ∃ C : Set (List Bool), IsOutfixFree C ∧ [] ∉ C ∧ ¬ IsInfixFree C := by
  refine ⟨{[true], [false, true, false]}, ?_, by decide, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) ⟨u, v, w, h1, h2⟩
    · rfl
    · cases u with
      | nil =>
        simp only [List.nil_append] at h1 h2
        subst h1
        have hsuf : [true] <:+ [false, true, false] := ⟨v, h2.symm⟩
        exact absurd hsuf (by decide)
      | cons c u' =>
        rcases List.cons.inj h1.symm with ⟨rfl, htail⟩
        have hu' : u' = [] := (List.append_eq_nil_iff.mp htail).1
        subst hu'
        have hpref : [true] <+: [false, true, false] := ⟨v ++ w, by simpa using h2.symm⟩
        exact absurd hpref (by decide)
    · have hlen : ([false, true, false] : List Bool).length ≤ ([true] : List Bool).length := by
        rw [h1, h2]
        simp only [List.length_append]
        omega
      simp at hlen
    · rfl
  · intro hinf
    have heq : [true] = [false, true, false] :=
      hinf _ (by simp) _ (by simp) (by decide)
    exact absurd heq (by decide)

/-- Strictness: there exists a binary prefix-free code (not containing `[]`) that is not
suffix-free (`{[0], [1,0]}`). -/
theorem exists_isPrefixFree_not_isSuffixFree :
    ∃ C : Set (List Bool), IsPrefixFree C ∧ [] ∉ C ∧ ¬ IsSuffixFree C := by
  refine ⟨{[false], [true, false]}, ?_, by decide, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) hp
    · rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rfl
  · intro hsuf
    exact absurd (hsuf [false] (by simp) [true, false] (by simp) ⟨[true], rfl⟩) (by decide)

/-- Strictness: there exists a binary suffix-free code (not containing `[]`) that is not
prefix-free (`{[0], [0,1]}`). -/
theorem exists_isSuffixFree_not_isPrefixFree :
    ∃ C : Set (List Bool), IsSuffixFree C ∧ [] ∉ C ∧ ¬ IsPrefixFree C := by
  refine ⟨{[false], [false, true]}, ?_, by decide, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl) hs
    · rfl
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
    · rfl
  · intro hpref
    exact absurd (hpref [false] (by simp) [false, true] (by simp) ⟨[true], rfl⟩) (by decide)

/-- Strictness: there exists a finite uniquely decodable binary code that is neither prefix-free
nor suffix-free (`{[0,1], [0,1,1], [0,0,1,1]}`). -/
theorem exists_isUniquelyDecodable_not_isPrefixFree_not_isSuffixFree :
    ∃ C : Set (List Bool),
      IsUniquelyDecodable C ∧ ¬ IsPrefixFree C ∧ ¬ IsSuffixFree C := by
  let C : Set (List Bool) := {[false, true], [false, true, true], [false, false, true, true]}
  have hhead : ∀ L : List (List Bool), (∀ w ∈ L, w ∈ C) →
      ∀ b t, L.flatten = b :: t → b = false := by
    intro L hL b t hflat
    cases L with
    | nil => simp at hflat
    | cons w ws =>
      rcases hL w List.mem_cons_self with rfl | rfl | rfl
      · exact (List.cons.inj hflat).1.symm
      · exact (List.cons.inj hflat).1.symm
      · exact (List.cons.inj hflat).1.symm
  refine ⟨C, ?_, ?_, ?_⟩
  · intro L₁ L₂ h₁ h₂ hflat
    induction L₁ generalizing L₂ with
    | nil =>
      cases L₂ with
      | nil => rfl
      | cons w ws =>
        rcases h₂ w List.mem_cons_self with rfl | rfl | rfl <;> simp at hflat
    | cons c₁ R₁ ih =>
      cases L₂ with
      | nil =>
        rcases h₁ c₁ List.mem_cons_self with rfl | rfl | rfl <;> simp at hflat
      | cons c₂ R₂ =>
        have hc : c₁ = c₂ := by
          rcases h₁ c₁ List.mem_cons_self with rfl | rfl | rfl <;>
          rcases h₂ c₂ List.mem_cons_self with rfl | rfl | rfl
          · rfl
          · exfalso
            simp only [List.flatten_cons, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at hflat
            exact absurd (hhead R₁ (fun w hw => h₁ w (List.mem_cons_of_mem _ hw)) true _ hflat)
              (by decide)
          · simp at hflat
          · exfalso
            simp only [List.flatten_cons, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at hflat
            exact absurd (hhead R₂ (fun w hw => h₂ w (List.mem_cons_of_mem _ hw)) true _ hflat.symm)
              (by decide)
          · rfl
          · simp at hflat
          · simp at hflat
          · simp at hflat
          · rfl
        subst hc
        congr 1
        have htail : R₁.flatten = R₂.flatten := by
          simp only [List.flatten_cons] at hflat
          exact List.append_cancel_left hflat
        exact ih R₂ (fun w hw => h₁ w (List.mem_cons_of_mem _ hw))
          (fun w hw => h₂ w (List.mem_cons_of_mem _ hw)) htail
  · intro hpf
    exact absurd (hpf [false, true] (by simp [C]) [false, true, true] (by simp [C])
      ⟨[true], rfl⟩) (by decide)
  · intro hsf
    exact absurd (hsf [false, true, true] (by simp [C]) [false, false, true, true] (by simp [C])
      ⟨[false], rfl⟩) (by decide)

/-- Boundary witness: a finite set of nonempty binary words that fails unique decodability
(`{[0], [0,1], [1,0]}`, where `0 · 10 = 01 · 0`). -/
theorem exists_not_isUniquelyDecodable_of_nil_notMem :
    ∃ C : Set (List Bool), [] ∉ C ∧ ¬ IsUniquelyDecodable C := by
  refine ⟨{[false], [false, true], [true, false]}, by decide, fun hud => ?_⟩
  have heq : [[false], [true, false]] = [[false, true], [false]] :=
    hud [[false], [true, false]] [[false, true], [false]]
      (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp
        · rw [List.mem_singleton.mp hw']
          simp)
      (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · simp
        · rw [List.mem_singleton.mp hw']
          simp) rfl
  exact absurd heq (by decide)

end StrictSeparations

section PrefixCodeDecidabilityAndDecoding

variable {α : Type*} [DecidableEq α]

/-- Computable decidability of suffix-freeness for finite word sets. -/
instance decidableIsSuffixFree (S : Finset (List α)) :
    Decidable (IsSuffixFree (S : Set (List α))) :=
  decidable_of_iff (∀ x ∈ S, ∀ y ∈ S, x <:+ y → x = y) Iff.rfl

/-- Left-to-right scanner returning the shortest nonempty prefix of `acc.reverse ++ w` of length
greater than `acc.length` that belongs to `S`, together with the unconsumed suffix. -/
@[expose] def prefixSplitAux (S : Finset (List α)) :
    List α → List α → Option (List α × List α)
  | _, [] => none
  | acc, a :: rest =>
    let cand := (a :: acc).reverse
    if cand ∈ S then some (cand, rest) else prefixSplitAux S (a :: acc) rest

/-- Find the shortest nonempty prefix of `w` belonging to `S`, paired with the remaining suffix. -/
@[expose] def prefixSplit? (S : Finset (List α)) (w : List α) : Option (List α × List α) :=
  prefixSplitAux S [] w

private theorem prefixSplitAux_spec {S : Finset (List α)} {acc w u rest : List α}
    (h : prefixSplitAux S acc w = some (u, rest)) :
    u ∈ S ∧ acc.reverse ++ w = u ++ rest ∧ acc.length < u.length := by
  induction w generalizing acc with
  | nil => simp [prefixSplitAux] at h
  | cons a t ih =>
    simp only [prefixSplitAux] at h
    split_ifs at h with hmem
    · rcases Option.some.inj h with ⟨rfl, rfl⟩
      refine ⟨hmem, ?_, ?_⟩
      · simp [List.append_assoc]
      · simp
    · rcases ih h with ⟨huS, heq, hlen⟩
      refine ⟨huS, ?_, ?_⟩
      · simpa [List.append_assoc] using heq
      · simp only [List.length_cons] at hlen
        omega

/-- Soundness of `prefixSplit?`: any returned split `(u, rest)` satisfies `u ∈ S`, `u ≠ []`,
and `u ++ rest = w`. -/
theorem prefixSplit?_spec {S : Finset (List α)} {w u rest : List α}
    (h : prefixSplit? S w = some (u, rest)) :
    u ∈ S ∧ u ≠ [] ∧ u ++ rest = w := by
  rcases prefixSplitAux_spec h with ⟨huS, heq, hlen⟩
  refine ⟨huS, List.ne_nil_of_length_pos (by simpa using hlen), by simpa using heq.symm⟩

private theorem prefixSplitAux_append_of_isPrefixFree {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) {acc t rest : List α}
    (ht : t ≠ []) (hmem : acc.reverse ++ t ∈ S) :
    prefixSplitAux S acc (t ++ rest) = some (acc.reverse ++ t, rest) := by
  induction t generalizing acc with
  | nil => exact absurd rfl ht
  | cons a ts ih =>
    cases ts with
    | nil =>
      have hcand : (a :: acc).reverse = acc.reverse ++ [a] := by simp
      simp [prefixSplitAux, hcand, hmem]
    | cons b bs =>
      have hcand_eq : (a :: acc).reverse = acc.reverse ++ [a] := by simp
      have hnotmem : (a :: acc).reverse ∉ S := by
        intro hcandS
        have hpref : (a :: acc).reverse <+: acc.reverse ++ (a :: b :: bs) :=
          ⟨b :: bs, by simp [List.append_assoc]⟩
        have heq := hpf _ hcandS _ hmem hpref
        have hlen := congrArg List.length heq
        simp at hlen
      rw [List.cons_append, prefixSplitAux]
      simp only [hnotmem, ↓reduceIte]
      have hmem' : (a :: acc).reverse ++ (b :: bs) ∈ S := by
        simpa [hcand_eq, List.append_assoc] using hmem
      have hstep := ih (acc := a :: acc) (List.cons_ne_nil b bs) hmem'
      simpa [hcand_eq, List.append_assoc] using hstep

/-- Completeness of `prefixSplit?` on prefix-free codes: given a nonempty codeword `u ∈ S` and any
suffix `rest`, `prefixSplit? S (u ++ rest) = some (u, rest)`. -/
theorem prefixSplit?_append_of_isPrefixFree {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) {u rest : List α}
    (hu : u ∈ S) (hne : u ≠ []) :
    prefixSplit? S (u ++ rest) = some (u, rest) := by
  simpa [prefixSplit?] using prefixSplitAux_append_of_isPrefixFree hpf (acc := []) hne (by simpa)

/-- Fuel-bounded greedy left-to-right decoder for a finite prefix code `S`. -/
@[expose] def prefixDecodeFuel (S : Finset (List α)) : ℕ → List α → Option (List (List α))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, a :: w =>
    match prefixSplit? S (a :: w) with
    | none => none
    | some (u, rest) => (prefixDecodeFuel S fuel rest).map (u :: ·)

/-- Computable greedy left-to-right online decoder for a finite prefix code `S`. -/
@[expose] def prefixDecode (S : Finset (List α)) (w : List α) : Option (List (List α)) :=
  prefixDecodeFuel S w.length w

@[simp]
theorem prefixDecode_nil (S : Finset (List α)) : prefixDecode S [] = some [] := by
  simp [prefixDecode, prefixDecodeFuel]

private theorem prefixDecodeFuel_sound {S : Finset (List α)} :
    ∀ (fuel : ℕ) (w : List α) (L : List (List α)),
      prefixDecodeFuel S fuel w = some L → (∀ c ∈ L, c ∈ S) ∧ L.flatten = w
  | _, [], L, h => by
    simp only [prefixDecodeFuel, Option.some.injEq] at h
    subst h
    exact ⟨by simp, rfl⟩
  | 0, _ :: _, _, h => by simp [prefixDecodeFuel] at h
  | fuel + 1, a :: w, L, h => by
    simp only [prefixDecodeFuel] at h
    cases hsp : prefixSplit? S (a :: w) with
    | none => simp [hsp] at h
    | some ur =>
      rcases ur with ⟨u, rest⟩
      simp only [hsp, Option.map_eq_some_iff] at h
      rcases h with ⟨L', hdec', rfl⟩
      rcases prefixSplit?_spec hsp with ⟨huS, _, heq⟩
      rcases prefixDecodeFuel_sound fuel rest L' hdec' with ⟨hL'S, hL'flat⟩
      refine ⟨fun c hc => (List.mem_cons.mp hc).elim (· ▸ huS) (hL'S c), ?_⟩
      simp [hL'flat, heq]

/-- Soundness of `prefixDecode`: whenever `prefixDecode S w = some L`, every word in `L` belongs to
`S` and `L.flatten = w` (without assuming `S` is prefix-free). -/
theorem prefixDecode_sound {S : Finset (List α)} {w : List α} {L : List (List α)}
    (h : prefixDecode S w = some L) :
    (∀ c ∈ L, c ∈ S) ∧ L.flatten = w :=
  prefixDecodeFuel_sound w.length w L h

private theorem prefixDecodeFuel_flatten {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S) :
    ∀ (L : List (List α)) (fuel : ℕ), L.flatten.length ≤ fuel → (∀ c ∈ L, c ∈ S) →
      prefixDecodeFuel S fuel L.flatten = some L
  | [], _, _, _ => by simp [prefixDecodeFuel]
  | c :: cs, fuel, hfuel, hL => by
    have hcS : c ∈ S := hL c List.mem_cons_self
    have hcne : c ≠ [] := fun hnil => hε (hnil ▸ hcS)
    cases hc : c with
    | nil => exact absurd hc hcne
    | cons a ct =>
      cases fuel with
      | zero =>
        simp only [hc, List.flatten_cons, List.cons_append, List.length_cons] at hfuel
        omega
      | succ fuel =>
        have hsp : prefixSplit? S (a :: (ct ++ cs.flatten)) = some (a :: ct, cs.flatten) :=
          prefixSplit?_append_of_isPrefixFree hpf (hc ▸ hcS) (List.cons_ne_nil a ct)
        have hcs_fuel : cs.flatten.length ≤ fuel := by
          simp only [hc, List.flatten_cons, List.cons_append, List.length_cons,
            List.length_append] at hfuel
          omega
        have ih := prefixDecodeFuel_flatten hpf hε cs fuel hcs_fuel
          (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        simp only [List.flatten_cons, List.cons_append, prefixDecodeFuel, hsp, ih, Option.map_some]

/-- Completeness of `prefixDecode` on finite prefix codes: decoding the concatenation `L.flatten`
of codewords from a prefix-free code `S` (`[] ∉ S`) recovers `L` exactly. -/
theorem prefixDecode_flatten {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S)
    {L : List (List α)} (hL : ∀ c ∈ L, c ∈ S) :
    prefixDecode S L.flatten = some L :=
  prefixDecodeFuel_flatten hpf hε L L.flatten.length le_rfl hL

/-- Exact specification of `prefixDecode` for finite prefix codes (`[] ∉ S`). -/
theorem prefixDecode_eq_some_iff {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S)
    {w : List α} {L : List (List α)} :
    prefixDecode S w = some L ↔ (∀ c ∈ L, c ∈ S) ∧ L.flatten = w :=
  ⟨prefixDecode_sound, fun ⟨hL, hflat⟩ => hflat ▸ prefixDecode_flatten hpf hε hL⟩

/-- Decidable membership in `submonoidOfLanguage S` (equivalently `S∗`) for a finite prefix code
`S` (`[] ∉ S`) via `prefixDecode`. -/
theorem mem_submonoidOfLanguage_iff_prefixDecode_isSome {S : Finset (List α)}
    (hpf : IsPrefixFree (S : Set (List α))) (hε : [] ∉ S) (w : List α) :
    FreeMonoid.ofList w ∈ submonoidOfLanguage (S : Set (List α)) ↔
      (prefixDecode S w).isSome = true := by
  rw [mem_submonoidOfLanguage_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨L, hL, hLS⟩
    exact ⟨L, (prefixDecode_eq_some_iff hpf hε).mpr ⟨hLS, hL.symm⟩⟩
  · rintro ⟨L, hdec⟩
    rcases (prefixDecode_eq_some_iff hpf hε).mp hdec with ⟨hLS, hflat⟩
    exact ⟨L, hflat.symm, hLS⟩

/-! ### Checked computable evaluation witnesses -/

private example : IsSuffixFree (({[false], [false, true], [true, true]} : Finset (List Bool)) :
    Set (List Bool)) := by decide

private example : ¬ IsSuffixFree (({[false], [true, false]} : Finset (List Bool)) :
    Set (List Bool)) := by decide

private example :
    prefixDecode ({[false], [true, false], [true, true]} : Finset (List Bool))
      [true, false, false, true, true] =
      some [[true, false], [false], [true, true]] := by decide

private example :
    prefixDecode ({[false], [true, false], [true, true]} : Finset (List Bool))
      [true, false, true] = none := by decide

end PrefixCodeDecidabilityAndDecoding

end Cslib.Language
