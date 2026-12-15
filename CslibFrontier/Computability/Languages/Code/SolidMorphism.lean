/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid

/-!
# Morphic images of solid codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 11.6, p. 591] state that a
non-erasing morphism `φ` maps solid codes onto solid codes iff `φ` is injective on letters and
`{φ(a), φ(b)}` is a solid code for all letters `a, b`. The first part of the theorem, closure
under inverse non-erasing morphisms, is `Cslib.Language.IsSolid.preimage`; this module proves
the second part (`forall_isSolid_image_iff`).

The proof rests on the synchronization property of solid codes: an occurrence of a codeword in
a product of codewords is one of the factors (`IsSolid.exists_eq_take_of_flatten_eq`).

## Main results

* `Cslib.Language.isSolid_iff_forall_pair`: solidity is a property of pairs of words.
* `Cslib.Language.IsSolid.exists_eq_take_of_flatten_eq`: synchronization.
* `Cslib.Language.IsSolid.image`: the image of a solid code under a morphism that is injective
  on letters and maps the letters to a solid code is a solid code.
* `Cslib.Language.forall_isSolid_image_iff`: Theorem 11.6 (second part).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α β : Type*} {K C : Set (List α)}

/-- Solidity is a property of pairs: a language is a solid code iff each set of at most two of
its words is. -/
theorem isSolid_iff_forall_pair :
    IsSolid K ↔ ∀ u ∈ K, ∀ v ∈ K, IsSolid ({u, v} : Set (List α)) := by
  constructor
  · intro hK u hu v hv
    have hsub : ({u, v} : Set (List α)) ⊆ K := Set.insert_subset hu (by simpa using hv)
    exact ⟨fun h => hK.1 (hsub h), fun x hx y hy => hK.2.1 x (hsub hx) y (hsub hy),
      fun u₁ u₂ u₃ h₁ h₂ h₃ hx hy => hK.2.2 u₁ u₂ u₃ h₁ h₂ h₃ (hsub hx) (hsub hy)⟩
  · intro h
    refine ⟨fun hε => (h [] hε [] hε).1 (Set.mem_insert _ _), fun x hx y hy => ?_,
      fun u₁ u₂ u₃ h₁ h₂ h₃ hx hy => ?_⟩
    · exact (h x hx y hy).2.1 x (Set.mem_insert _ _) y (by simp)
    · exact (h _ hx _ hy).2.2 u₁ u₂ u₃ h₁ h₂ h₃ (Set.mem_insert _ _) (by simp)

/-- Over a prefix code of nonempty words, a factorization that is a prefix of another as a word
is a prefix of it as a list of codewords. -/
theorem prefix_of_flatten_append_eq {C : Set (List α)} (hC : IsPrefixFree C) (hε : [] ∉ C) :
    ∀ {U V : List (List α)} {y : List α}, (∀ c ∈ U, c ∈ C) → (∀ c ∈ V, c ∈ C) →
      U.flatten ++ y = V.flatten → U <+: V
  | [], _, _, _, _, _ => List.nil_prefix
  | c :: U, [], y, hU, _, h => by
    have hc : c ≠ [] := fun h' => hε (h' ▸ hU c List.mem_cons_self)
    simp only [List.flatten_cons, List.flatten_nil, List.append_assoc,
      List.append_eq_nil_iff] at h
    exact (hc h.1).elim
  | c :: U, d :: V, y, hU, hV, h => by
    have hcC := hU c List.mem_cons_self
    have hdC := hV d List.mem_cons_self
    simp only [List.flatten_cons, List.append_assoc] at h
    have hcd : c = d := by
      rcases List.prefix_or_prefix_of_prefix (⟨_, h⟩ : c <+: d ++ V.flatten)
        (List.prefix_append d _) with h' | h'
      · exact hC c hcC d hdC h'
      · exact (hC d hdC c hcC h').symm
    subst hcd
    have := prefix_of_flatten_append_eq hC hε (U := U) (V := V) (y := y)
      (fun x hx => hU x (List.mem_cons_of_mem _ hx)) (fun x hx => hV x (List.mem_cons_of_mem _ hx))
      (by simpa using List.append_cancel_left h)
    exact List.cons_prefix_cons.mpr ⟨rfl, this⟩

/-- **Synchronization in solid codes.** An occurrence of a codeword `c` in a product `L` of
codewords is one of the factors: it starts after the first `i` factors and `c = L[i]`. -/
theorem IsSolid.exists_eq_take_of_flatten_eq (hC : IsSolid C) {c : List α} (hc : c ∈ C) :
    ∀ {L : List (List α)} {x y : List α}, (∀ d ∈ L, d ∈ C) → L.flatten = x ++ c ++ y →
      ∃ i, ∃ hi : i < L.length, x = (L.take i).flatten ∧ L[i] = c
  | [], x, y, _, h => by
    have hc0 : c ≠ [] := fun h' => hC.1 (h' ▸ hc)
    simp only [List.flatten_nil] at h
    exact (hc0 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.symm).1).2).elim
  | d :: L, x, y, hL, h => by
    have hdC := hL d List.mem_cons_self
    have hL' : ∀ e ∈ L, e ∈ C := fun e he => hL e (List.mem_cons_of_mem _ he)
    have hc0 : c ≠ [] := fun h' => hC.1 (h' ▸ hc)
    simp only [List.flatten_cons, List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a, rfl, ha⟩ | ⟨m, hm, hmc⟩
    · obtain ⟨i, hi, hx, hLi⟩ := hC.exists_eq_take_of_flatten_eq hc hL' (x := a) (y := y)
        (by simpa using ha)
      exact ⟨i + 1, by simp; omega, by simp [hx], by simpa using hLi⟩
    · -- the occurrence of `c` starts inside `d`
      rcases eq_or_ne m [] with rfl | hm0
      · obtain ⟨i, hi, hx, hLi⟩ := hC.exists_eq_take_of_flatten_eq hc hL' (x := []) (y := y)
          (by simpa using hmc.symm)
        exact ⟨i + 1, by simp; omega, by simp [hm, hx], by simpa using hLi⟩
      rcases eq_or_ne x [] with rfl | hx0
      · refine ⟨0, by simp, by simp, ?_⟩
        simp only [List.nil_append] at hm
        subst hm
        simp only [List.getElem_cons_zero]
        rcases List.prefix_or_prefix_of_prefix (⟨_, hmc⟩ : c <+: d ++ L.flatten)
          (List.prefix_append d _) with h' | h'
        · exact (hC.2.1 c hc d hdC h'.isInfix).symm
        · exact hC.2.1 d hdC c hc h'.isInfix
      · exfalso
        rcases List.prefix_or_prefix_of_prefix (⟨_, hmc⟩ : c <+: m ++ L.flatten)
          (List.prefix_append m _) with ⟨t, ht⟩ | ⟨t, ht⟩
        · -- `c` is an infix of `d = x ++ m`, so `c = d`, impossible as `x ≠ []`
          have := congrArg List.length (hC.2.1 c hc d hdC ⟨x, t, by rw [hm, ← ht]; simp⟩)
          rw [hm, ← ht] at this
          simp only [List.length_append] at this
          exact hx0 (List.eq_nil_of_length_eq_zero (by omega))
        · rcases eq_or_ne t [] with rfl | ht0
          · have := congrArg List.length (hC.2.1 c hc d hdC ⟨x, [], by simp [hm, ← ht]⟩)
            rw [hm, ← ht] at this
            simp only [List.length_append, List.length_nil] at this
            exact hx0 (List.eq_nil_of_length_eq_zero (by omega))
          · exact hC.2.2 x m t hx0 hm0 ht0 (hm ▸ hdC) (ht ▸ hc)

variable (f : _root_.Language.Hom α β)

theorem hom_eq_flatten_map (w : List α) : f w = (w.map fun a => f [a]).flatten := by
  induction w with
  | nil => simp
  | cons a w ih => rw [_root_.Language.Hom.map_cons, ih]; simp

variable {f}

theorem eq_append_of_map_prefix {g : α → List β} (hinj : Function.Injective g)
    {l₁ l₂ : List α} (h : l₁.map g <+: l₂.map g) : ∃ w, l₂ = l₁ ++ w := by
  obtain ⟨W, hW⟩ := h
  have hlen : l₁.length ≤ l₂.length := by
    have := congrArg List.length hW
    simp only [List.length_append, List.length_map] at this
    omega
  refine ⟨l₂.drop l₁.length, ?_⟩
  have := congrArg (List.take l₁.length) hW
  rw [List.take_left' (by simp), ← List.map_take] at this
  have h' := List.map_injective_iff.mpr hinj this
  calc l₂ = l₂.take l₁.length ++ l₂.drop l₁.length := (List.take_append_drop _ _).symm
    _ = l₁ ++ l₂.drop l₁.length := by rw [← h']

section Images

variable {g : α → List β}

theorem mem_range_of_mem_map {w : List α} {c : List β} (hc : c ∈ w.map g) : c ∈ Set.range g := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨a, rfl⟩

theorem flatten_map_eq_take_append_drop (w : List α) (i : ℕ) :
    (w.map g).flatten = ((w.map g).take i).flatten ++ ((w.drop i).map g).flatten := by
  rw [← List.flatten_append, List.map_drop, List.take_append_drop]

/-- Over a solid code `g(α)` with `g` injective, a product of codewords followed by `y` that
equals another product determines a prefix of the factorization. -/
theorem IsSolid.exists_eq_append_of_flatten_map (hinj : Function.Injective g)
    (hC : IsSolid (Set.range g)) {u v : List α} {y : List β}
    (h : (u.map g).flatten ++ y = (v.map g).flatten) : ∃ w, v = u ++ w :=
  eq_append_of_map_prefix hinj (prefix_of_flatten_append_eq
    (fun x hx y hy h => hC.2.1 x hx y hy h.isInfix) hC.1
    (fun _ => mem_range_of_mem_map) (fun _ => mem_range_of_mem_map) h)

/-- The infix part of `IsSolid.image`, for the word map `w ↦ (w.map g).flatten`. -/
theorem IsSolid.eq_of_infix_flatten_map (hK : IsSolid K) (hinj : Function.Injective g)
    (hC : IsSolid (Set.range g)) {u v : List α} (hu : u ∈ K) (hv : v ∈ K)
    (h : (u.map g).flatten <:+: (v.map g).flatten) : u = v := by
  obtain ⟨x, y, hxy⟩ := h
  have hu0 : u ≠ [] := fun h => hK.1 (h ▸ hu)
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu0
  have hocc : (v.map g).flatten = x ++ g a ++ ((u'.map g).flatten ++ y) := by
    rw [← hxy]
    simp [List.append_assoc]
  obtain ⟨i, -, hx, -⟩ :=
    hC.exists_eq_take_of_flatten_eq ⟨a, rfl⟩ (fun _ => mem_range_of_mem_map) hocc
  have hdrop : ((a :: u').map g).flatten ++ y = ((v.drop i).map g).flatten := by
    have h1 := flatten_map_eq_take_append_drop (g := g) v i
    rw [← hx, ← hxy, List.append_assoc] at h1
    exact List.append_cancel_left h1
  obtain ⟨w, hw⟩ := hC.exists_eq_append_of_flatten_map hinj hdrop
  exact hK.2.1 _ hu _ hv ⟨v.take i, w, by rw [List.append_assoc, ← hw, List.take_append_drop]⟩

/-- The overlap part of `IsSolid.image`, when the first codeword of the second word fits in the
overlap. -/
theorem IsSolid.not_overlap_flatten_map_of_le (hK : IsSolid K) (hinj : Function.Injective g)
    (hC : IsSolid (Set.range g)) {u : List α} {b : α} {v' : List α} (hu : u ∈ K)
    (hv : b :: v' ∈ K) {p s t : List β} (hp : p ≠ []) (hs : s ≠ []) (ht : t ≠ [])
    (hpu : (u.map g).flatten = p ++ s) (hsv : ((b :: v').map g).flatten = s ++ t)
    (hle : (g b).length ≤ s.length) : False := by
  have hsv' : s ++ t = g b ++ (v'.map g).flatten := by rw [← hsv]; simp
  obtain ⟨r, hr⟩ := List.prefix_of_prefix_length_le
    (List.prefix_append (g b) ((v'.map g).flatten)) (⟨t, hsv'⟩ : s <+: _) hle
  have hocc : (u.map g).flatten = p ++ g b ++ r := by rw [hpu, ← hr, List.append_assoc]
  obtain ⟨i, -, hx, -⟩ :=
    hC.exists_eq_take_of_flatten_eq ⟨b, rfl⟩ (fun _ => mem_range_of_mem_map) hocc
  have hsdrop : s = ((u.drop i).map g).flatten := by
    have h1 := flatten_map_eq_take_append_drop (g := g) u i
    rw [← hx, hpu] at h1
    exact List.append_cancel_left h1
  obtain ⟨w, hw⟩ := hC.exists_eq_append_of_flatten_map hinj (u := u.drop i) (v := b :: v')
    (y := t) (by rw [← hsdrop, hsv])
  have hw0 : w ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hw
    rw [hw, ← hsdrop] at hsv
    exact ht (by simpa using hsv)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hp (by simpa using hx)
  have hd0 : u.drop i ≠ [] := fun h => hs (by rw [hsdrop, h]; rfl)
  have ht0 : u.take i ≠ [] := by
    rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · exact hi0 h
    · exact hK.1 (h ▸ hu)
  exact hK.2.2 (u.take i) (u.drop i) w ht0 hd0 hw0 (by rwa [List.take_append_drop]) (hw ▸ hv)

/-- The overlap part of `IsSolid.image`, when the overlap is shorter than the first codeword of
the second word. -/
theorem IsSolid.not_overlap_flatten_map_of_lt (hK : IsSolid K) (hC : IsSolid (Set.range g))
    {u : List α} {b : α} {v' : List α} (hu : u ∈ K) {p s t : List β} (hs : s ≠ [])
    (hpu : (u.map g).flatten = p ++ s) (hsv : ((b :: v').map g).flatten = s ++ t)
    (hlt : s.length < (g b).length) : False := by
  have hsv' : s ++ t = g b ++ (v'.map g).flatten := by rw [← hsv]; simp
  obtain ⟨r, hr⟩ := List.prefix_of_prefix_length_le (⟨t, hsv'⟩ : s <+: _)
    (List.prefix_append (g b) _) hlt.le
  have hr0 : r ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hr
    rw [hr] at hlt
    exact lt_irrefl _ hlt
  have hu0 : u ≠ [] := fun h => hK.1 (h ▸ hu)
  obtain ⟨u', e, rfl⟩ := List.eq_nil_or_concat u |>.resolve_left hu0
  have hge : g e <:+ p ++ s := by
    rw [← hpu]
    simp
  rcases le_or_gt (g e).length s.length with hle' | hlt'
  · -- `g e` is a suffix of `s`, hence a proper infix of `g b`
    obtain ⟨q, hq⟩ := List.suffix_of_suffix_length_le hge (List.suffix_append p s) hle'
    have := congrArg List.length (hC.2.1 _ ⟨e, rfl⟩ _ ⟨b, rfl⟩ ⟨q, r, by rw [hq, hr]⟩)
    rw [← hr] at this
    simp only [List.length_append] at this
    have := List.length_pos_of_ne_nil hr0
    omega
  · -- `s` is a proper suffix of `g e` and a proper prefix of `g b`
    obtain ⟨q, hq⟩ := List.suffix_of_suffix_length_le (List.suffix_append p s) hge hlt'.le
    have hq0 : q ≠ [] := by
      rintro rfl
      rw [List.nil_append] at hq
      rw [hq] at hlt'
      exact lt_irrefl _ hlt'
    exact hC.2.2 q s r hq0 hs hr0 ⟨e, hq.symm⟩ ⟨b, hr.symm⟩

end Images

/-- The image of a solid code under a morphism that is injective on letters and maps the letters
to a solid code is a solid code. -/
theorem IsSolid.image (hK : IsSolid K) (hinj : Function.Injective fun a => f [a])
    (hC : IsSolid (Set.range fun a => f [a])) : IsSolid (f '' K) := by
  have hfw := hom_eq_flatten_map f
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil fun h => hK.1 (h ▸ hw)
    rw [_root_.Language.Hom.map_cons, List.append_eq_nil_iff] at h
    exact hC.1 ⟨a, h.1⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [hfw, hfw] at h ⊢
    rw [hK.eq_of_infix_flatten_map hinj hC hu hv h]
  · intro p s t hp hs ht ⟨u, hu, hpu⟩ ⟨v, hv, hsv⟩
    obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil fun h => hK.1 (h ▸ hv)
    rw [hfw] at hpu hsv
    rcases le_or_gt (f [b]).length s.length with hle | hlt
    · exact hK.not_overlap_flatten_map_of_le hinj hC hu hv hp hs ht hpu hsv hle
    · exact hK.not_overlap_flatten_map_of_lt hC hu hs hpu hsv hlt

/-- Two one-letter words form a solid code. -/
theorem isSolid_pair_singleton (a b : α) : IsSolid ({[a], [b]} : Set (List α)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx1 : x.length = 1 := by rcases hx with rfl | rfl <;> rfl
    have hy1 : y.length = 1 := by rcases hy with rfl | rfl <;> rfl
    exact hxy.eq_of_length (hx1.trans hy1.symm)
  · intro u₁ u₂ u₃ h₁ h₂ _ hx _
    have : (u₁ ++ u₂).length = 1 := by rcases hx with h | h <;> rw [h] <;> rfl
    have := List.length_pos_of_ne_nil h₁
    have := List.length_pos_of_ne_nil h₂
    simp only [List.length_append] at *
    omega

/-- A two-letter word with distinct letters forms a solid code. -/
theorem isSolid_singleton_pair {a b : α} (hab : a ≠ b) : IsSolid ({[a, b]} : Set (List α)) := by
  refine ⟨by simp, fun x hx y hy _ => hx.trans hy.symm, ?_⟩
  intro u₁ u₂ u₃ h₁ h₂ h₃ hx hy
  simp only [Set.mem_singleton_iff] at hx hy
  rcases u₁ with _ | ⟨x, _ | ⟨x', u₁⟩⟩
  · exact h₁ rfl
  · rcases u₂ with _ | ⟨y, _ | ⟨y', u₂⟩⟩
    · exact h₂ rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hx hy
      exact hab (hy.1.symm.trans hx.2.1)
    · simp at hx
  · rcases u₂ with _ | ⟨y, u₂⟩
    · exact h₂ rfl
    · simp at hx

/-- **Jürgensen–Konstantinidis, Theorem 11.6 (second part).** A non-erasing morphism maps every
solid code onto a solid code iff it is injective on letters and the images of any two letters
form a solid code. -/
theorem forall_isSolid_image_iff (hf : ∀ a, f [a] ≠ []) :
    (∀ K : Set (List α), IsSolid K → IsSolid (f '' K)) ↔
      Function.Injective (fun a => f [a]) ∧ ∀ a b, IsSolid ({f [a], f [b]} : Set (List β)) := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun a b => ?_⟩
    · simp only at hab
      by_contra hne
      have hsol := h {[a, b]} (isSolid_singleton_pair hne)
      rw [Set.image_singleton] at hsol
      have hab' : f [a, b] = f [a] ++ f [a] := by
        rw [_root_.Language.Hom.map_cons, hab]
      exact hsol.2.2 (f [a]) (f [a]) (f [a]) (hf a) (hf a) (hf a) hab'.symm hab'.symm
    · have := h {[a], [b]} (isSolid_pair_singleton a b)
      rwa [Set.image_insert_eq, Set.image_singleton] at this
  · rintro ⟨hinj, hpair⟩ K hK
    refine hK.image hinj (isSolid_iff_forall_pair.mpr ?_)
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hpair a b

end Cslib.Language
