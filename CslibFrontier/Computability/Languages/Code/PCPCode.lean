/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PostCorrespondence.Undecidable
public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Mathlib.InformationTheory.Coding.UniquelyDecodable

/-!
# Being a code is undecidable for linear languages

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 3.3] show that no algorithm
decides, given a linear grammar, whether the generated language is a code. The proof (due to
S. Yu) assigns to an instance `(U, V)` of Post's correspondence problem the language
`K = {#} ∪ K_U ∪ K_V`, where `K_U` consists of the words
`β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} $` and `K_V` of the words
`β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} $#` for `m ≥ 1`, and shows that `K` is a code
exactly when the instance has no solution.

This file formalizes that reduction for PCP instances `P : List (Domino α)` over the alphabet
`α ⊕ Mark` (the letters of `α` together with fresh markers `0`, `¢`, `$`, `#`). The index
`i` is written as `0^i ¢`, an injective `¢`-free encoding standing in for the binary
representation `β(i)¢` of the source (any such encoding works).

## Main results

* `PCPCode.pcpCode`: the language `K` of the instance.
* `PCPCode.isUniquelyDecodable_pcpCode_iff`: `K` is uniquely decodable iff the instance has no
  solution.
* `PCPCode.not_computablePred_isUniquelyDecodable_pcpCode`: hence no computable procedure
  decides, from the instance, whether its language is a code.
* `PCPCode.isPrefixFree_pcpPrefixLanguage_iff`,
  `PCPCode.not_computablePred_isPrefixFree_pcpPrefixLanguage`: dropping `#`, the language
  `K_U ∪ K_V` is a prefix code iff the instance has no solution, so being a prefix code is
  undecidable as well; reversing the words gives the same for suffix codes (the prefix and
  suffix parts of Theorem 9.5).
* `PCPCode.isInfixFree_pcpInfixLanguage_iff`, `PCPCode.isBiprefix_pcpInfixLanguage_iff`,
  `PCPCode.isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff`: the language
  `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣` is an infix code, a bifix code, and a prefix or suffix code
  (a `4`-ps-code) iff the instance has no solution, so these properties are undecidable too
  (the infix, bifix and `4`-ps parts of Theorem 9.5, with an end-marker construction in place
  of the source's).
-/

@[expose] public section

namespace Cslib.Language.PCPCode

open Cslib.PostCorrespondence InformationTheory

/-- The fresh marker letters `0`, `¢`, `$` and `#` of the construction, and the end markers
`⊢`, `⊣` used for bifix and infix codes. -/
inductive Mark
  | zero
  | cent
  | dollar
  | hash
  | left
  | right
  deriving DecidableEq

variable {α : Type*}

/-- The encoding `0^i ¢` of the index `i`. -/
def idx (i : ℕ) : List (α ⊕ Mark) := List.replicate i (.inr .zero) ++ [.inr .cent]

/-- The index block `idx i₀ ⋯ idx i_{k-1}`. -/
def indexBlock (is : List ℕ) : List (α ⊕ Mark) := is.flatMap idx

/-- The body `β(i_{m-1})¢ ⋯ β(i_0)¢ s_{i_0} ⋯ s_{i_{m-1}}` of a codeword, where `s` picks the
top or the bottom word of each domino. -/
def body (P : List (Domino α)) (side : List (Domino α) → List α)
    (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  indexBlock (is.reverse.map Fin.val) ++ (side (is.map P.get)).map .inl

/-- The codeword `β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} $` of `K_U`. -/
def topWord (P : List (Domino α)) (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  body P tops is ++ [.inr .dollar]

/-- The codeword `β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} $#` of `K_V`. -/
def bottomWord (P : List (Domino α)) (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  body P bottoms is ++ [.inr .dollar, .inr .hash]

/-- The language `K = {#} ∪ K_U ∪ K_V` of the PCP instance `P`
[JurgensenKonstantinidis1997, proof of Theorem 3.3]. -/
def pcpCode (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  {w | w = [.inr .hash] ∨ (∃ is, is ≠ [] ∧ w = topWord P is) ∨
    ∃ is, is ≠ [] ∧ w = bottomWord P is}

theorem idx_append_inj {i j : ℕ} {r s : List (α ⊕ Mark)} (h : idx i ++ r = idx j ++ s) :
    i = j ∧ r = s := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [idx, List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [idx, List.replicate_succ] at h
    | succ j =>
      simp only [idx, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg (· + 1) (ih h).1, (ih h).2⟩

theorem cent_mem_indexBlock {is : List ℕ} (h : is ≠ []) :
    (.inr .cent : α ⊕ Mark) ∈ indexBlock is := by
  obtain ⟨i, is, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [indexBlock, idx]

/-- Index blocks followed by words over `α` parse uniquely. -/
theorem indexBlock_append_inj {is js : List ℕ} {b c : List α}
    (h : indexBlock is ++ b.map .inl = indexBlock js ++ c.map (.inl : α → α ⊕ Mark)) :
    is = js ∧ b = c := by
  induction is generalizing js with
  | nil =>
    cases js with
    | nil => exact ⟨rfl, List.map_injective_iff.mpr Sum.inl_injective (by simpa using h)⟩
    | cons j js =>
      have hmem := cent_mem_indexBlock (α := α) (List.cons_ne_nil j js)
      have : (.inr .cent : α ⊕ Mark) ∈ b.map .inl := by
        simp only [indexBlock, List.flatMap_nil, List.nil_append] at h
        exact h ▸ List.mem_append_left _ hmem
      simp at this
  | cons i is ih =>
    cases js with
    | nil =>
      have hmem := cent_mem_indexBlock (α := α) (List.cons_ne_nil i is)
      have : (.inr .cent : α ⊕ Mark) ∈ c.map .inl := by
        simp only [indexBlock, List.flatMap_nil, List.nil_append] at h
        exact h ▸ List.mem_append_left _ hmem
      simp at this
    | cons j js =>
      simp only [indexBlock, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := idx_append_inj h
      obtain ⟨rfl, rfl⟩ := ih (js := js) h'
      exact ⟨rfl, rfl⟩

theorem dollar_notMem_body (P : List (Domino α)) (side : List (Domino α) → List α)
    (is : List (Fin P.length)) : (.inr .dollar : α ⊕ Mark) ∉ body P side is := by
  simp [body, indexBlock, idx, List.mem_replicate]

/-- Cutting two words at their first `$`. -/
theorem eq_of_append_dollar {p q r s : List (α ⊕ Mark)} (hp : .inr .dollar ∉ p)
    (hq : .inr .dollar ∉ q) (h : p ++ .inr .dollar :: r = q ++ .inr .dollar :: s) :
    p = q ∧ r = s := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simpa using h
    | cons b q =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hq
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hp
    | cons b q =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (fun hm => hp (List.mem_cons_of_mem _ hm))
        (fun hm => hq (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [this.1], this.2⟩

theorem exists_cons_body (P : List (Domino α)) (side : List (Domino α) → List α)
    {is : List (Fin P.length)} (h : is ≠ []) :
    ∃ m r, m ≠ Mark.hash ∧ body P side is = .inr m :: r := by
  obtain ⟨j, js, hj⟩ := List.exists_cons_of_ne_nil
    (by simpa using h : is.reverse.map Fin.val ≠ [])
  rcases j with _ | j
  · exact ⟨.cent, _, by simp, by simp [body, hj, indexBlock, idx]; rfl⟩
  · exact ⟨.zero, _, by simp, by simp [body, hj, indexBlock, idx, List.replicate_succ]; rfl⟩

theorem body_top_eq_body_bottom {P : List (Domino α)} {is js : List (Fin P.length)}
    (h : body P tops is = body P bottoms js) (hne : is ≠ []) : Solvable P := by
  obtain ⟨hidx, hside⟩ := indexBlock_append_inj h
  have hij : is = js := List.reverse_injective
    (List.map_injective_iff.mpr Fin.val_injective hidx)
  subst hij
  exact (solvable_iff_exists_indices P).mpr ⟨is, hne, hside⟩

theorem nil_notMem_pcpCode (P : List (Domino α)) : [] ∉ pcpCode P := by
  rintro (h | ⟨is, -, h⟩ | ⟨is, -, h⟩) <;> simp [topWord, bottomWord] at h

theorem hash_append_ne_body {P : List (Domino α)} {side : List (Domino α) → List α}
    {is : List (Fin P.length)} (hne : is ≠ []) {s t : List (α ⊕ Mark)} :
    [.inr .hash] ++ s ≠ body P side is ++ t := by
  obtain ⟨m, r, hm, hr⟩ := exists_cons_body P side hne
  rw [hr]
  simp only [List.cons_append, ne_eq, List.cons.injEq, Sum.inr.injEq,
    not_and]
  exact fun h => absurd h.symm hm

/-- Two codewords of `K` beginning the same message coincide, unless the instance is
solvable. -/
theorem eq_of_append_eq_append {P : List (Domino α)} (hP : ¬Solvable P)
    {x y s t : List (α ⊕ Mark)} (hx : x ∈ pcpCode P) (hy : y ∈ pcpCode P)
    (h : x ++ s = y ++ t) : x = y := by
  have hd := dollar_notMem_body P
  rcases hx with rfl | ⟨is, his, rfl⟩ | ⟨is, his, rfl⟩ <;>
    rcases hy with rfl | ⟨js, hjs, rfl⟩ | ⟨js, hjs, rfl⟩
  · rfl
  · exact (hash_append_ne_body (side := tops) (t := .inr .dollar :: t) hjs
      (by rw [h]; simp [topWord])).elim
  · exact (hash_append_ne_body (side := bottoms) (t := .inr .dollar :: .inr .hash :: t) hjs
      (by rw [h]; simp [bottomWord])).elim
  · exact (hash_append_ne_body (side := tops) (t := .inr .dollar :: s) his
      (by rw [← h]; simp [topWord])).elim
  · simp only [topWord, List.append_assoc, List.singleton_append] at h
    rw [topWord, topWord, (eq_of_append_dollar (hd _ _) (hd _ _) h).1]
  · simp only [topWord, bottomWord, List.append_assoc, List.cons_append] at h
    exact absurd (body_top_eq_body_bottom (eq_of_append_dollar (hd _ _) (hd _ _) h).1 his) hP
  · exact (hash_append_ne_body (side := bottoms) (t := .inr .dollar :: .inr .hash :: s) his
      (by rw [← h]; simp [bottomWord])).elim
  · simp only [topWord, bottomWord, List.append_assoc, List.cons_append] at h
    exact absurd (body_top_eq_body_bottom (eq_of_append_dollar (hd _ _) (hd _ _) h).1.symm hjs)
      hP
  · simp only [bottomWord, List.append_assoc, List.cons_append] at h
    rw [bottomWord, bottomWord, (eq_of_append_dollar (hd _ _) (hd _ _) h).1]

/-- **[JurgensenKonstantinidis1997, proof of Theorem 3.3]** The language `K` of a PCP instance
is a code exactly when the instance has no solution. -/
theorem isUniquelyDecodable_pcpCode_iff (P : List (Domino α)) :
    IsUniquelyDecodable (pcpCode P) ↔ ¬Solvable P := by
  constructor
  · intro hud hP
    obtain ⟨is, hne, heq⟩ := (solvable_iff_exists_indices P).mp hP
    have h := hud [topWord P is, [.inr .hash]] [bottomWord P is]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl)
          exacts [Or.inr (Or.inl ⟨is, hne, rfl⟩), Or.inl rfl])
      (fun w hw => (List.mem_singleton.mp hw) ▸
        (Or.inr (Or.inr ⟨is, hne, rfl⟩) : bottomWord P is ∈ pcpCode P))
      (by simp [topWord, bottomWord, body, heq])
    simp at h
  · intro hP L₁
    induction L₁ with
    | nil =>
      rintro (_ | ⟨y, L₂⟩) - h₂ h
      · rfl
      · simp only [List.flatten_nil, List.flatten_cons] at h
        have hy := (List.append_eq_nil_iff.mp h.symm).1
        exact (nil_notMem_pcpCode P (hy ▸ h₂ y List.mem_cons_self)).elim
    | cons x L₁ ih =>
      rintro (_ | ⟨y, L₂⟩) h₁ h₂ h
      · simp only [List.flatten_nil, List.flatten_cons] at h
        have hx := (List.append_eq_nil_iff.mp h).1
        exact (nil_notMem_pcpCode P (hx ▸ h₁ x List.mem_cons_self)).elim
      · simp only [List.flatten_cons] at h
        have hxy := eq_of_append_eq_append hP (h₁ x List.mem_cons_self)
          (h₂ y List.mem_cons_self) h
        subst hxy
        rw [ih L₂ (fun w hw => h₁ w (List.mem_cons_of_mem _ hw))
          (fun w hw => h₂ w (List.mem_cons_of_mem _ hw)) (List.append_cancel_left h)]

/-- **[JurgensenKonstantinidis1997, Theorem 3.3]** No computable procedure decides, from a PCP
instance over an alphabet with two distinct letters, whether its language `K` is a code. -/
theorem not_computablePred_isUniquelyDecodable_pcpCode [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsUniquelyDecodable (pcpCode P) := by
  intro h
  have hs : (fun P : List (Domino α) => ¬IsUniquelyDecodable (pcpCode P)) = Solvable :=
    funext fun P => propext <| by rw [isUniquelyDecodable_pcpCode_iff, not_not]
  exact not_computablePred_solvable hab (hs ▸ h.not)

/-! ### Prefix codes and suffix codes (Theorem 9.5) -/

/-- The language `K_U ∪ K_V` of a PCP instance: `K` without the word `#`. -/
def pcpPrefixLanguage (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  {w | (∃ is, is ≠ [] ∧ w = topWord P is) ∨ ∃ is, is ≠ [] ∧ w = bottomWord P is}

theorem pcpPrefixLanguage_subset (P : List (Domino α)) : pcpPrefixLanguage P ⊆ pcpCode P :=
  fun _ hw => Or.inr hw

/-- **[JurgensenKonstantinidis1997, proof of Theorem 9.5]** The language `K_U ∪ K_V` of a PCP
instance is a prefix code exactly when the instance has no solution. -/
theorem isPrefixFree_pcpPrefixLanguage_iff (P : List (Domino α)) :
    IsPrefixFree (pcpPrefixLanguage P) ↔ ¬Solvable P := by
  constructor
  · intro hpf hP
    obtain ⟨is, hne, heq⟩ := (solvable_iff_exists_indices P).mp hP
    have h := hpf (topWord P is) (Or.inl ⟨is, hne, rfl⟩) (bottomWord P is)
      (Or.inr ⟨is, hne, rfl⟩) ⟨[.inr .hash], by simp [topWord, bottomWord, body, heq]⟩
    have := congrArg List.length h
    simp [topWord, bottomWord, body, heq] at this
  · rintro hP x hx y hy ⟨t, rfl⟩
    exact eq_of_append_eq_append hP (pcpPrefixLanguage_subset P hx)
      (pcpPrefixLanguage_subset P hy) (List.append_nil _).symm

/-- A set of words is suffix-free iff the set of their reversals is prefix-free. -/
theorem isSuffixFree_image_reverse_iff {β : Type*} (L : Set (List β)) :
    IsSuffixFree (List.reverse '' L) ↔ IsPrefixFree L := by
  constructor
  · intro h x hx y hy hxy
    exact List.reverse_injective (h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ (by simpa using hxy))
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [h x hx y hy (List.reverse_suffix.mp hxy)]

/-- **[JurgensenKonstantinidis1997, proof of Theorem 9.5]** The reversal of `K_U ∪ K_V` is a
suffix code exactly when the instance has no solution. -/
theorem isSuffixFree_reverse_pcpPrefixLanguage_iff (P : List (Domino α)) :
    IsSuffixFree (List.reverse '' pcpPrefixLanguage P) ↔ ¬Solvable P := by
  rw [isSuffixFree_image_reverse_iff, isPrefixFree_pcpPrefixLanguage_iff]

private theorem not_computablePred_of_iff [Primcodable α] {a b : α} (hab : a ≠ b)
    {Q : List (Domino α) → Prop} (hQ : ∀ P, Q P ↔ ¬Solvable P) : ¬ComputablePred Q := by
  intro h
  have hs : (fun P : List (Domino α) => ¬Q P) = Solvable :=
    funext fun P => propext <| by rw [hQ, not_not]
  exact not_computablePred_solvable hab (hs ▸ h.not)

/-- **[JurgensenKonstantinidis1997, Theorem 9.5, prefix codes]** No computable procedure decides,
from a PCP instance over an alphabet with two distinct letters, whether `K_U ∪ K_V` is a prefix
code. -/
theorem not_computablePred_isPrefixFree_pcpPrefixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsPrefixFree (pcpPrefixLanguage P) :=
  not_computablePred_of_iff hab isPrefixFree_pcpPrefixLanguage_iff

/-- **[JurgensenKonstantinidis1997, Theorem 9.5, suffix codes]** No computable procedure decides,
from a PCP instance over an alphabet with two distinct letters, whether the reversal of
`K_U ∪ K_V` is a suffix code. -/
theorem not_computablePred_isSuffixFree_reverse_pcpPrefixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) =>
      IsSuffixFree (List.reverse '' pcpPrefixLanguage P) :=
  not_computablePred_of_iff hab isSuffixFree_reverse_pcpPrefixLanguage_iff

/-! ### Bifix codes, `4`-ps-codes and infix codes (Theorem 9.5) -/

theorem end_markers_notMem {P : List (Domino α)} {w : List (α ⊕ Mark)}
    (hw : w ∈ pcpPrefixLanguage P) : .inr .left ∉ w ∧ .inr .right ∉ w := by
  rcases hw with ⟨is, -, rfl⟩ | ⟨is, -, rfl⟩ <;>
    simp [topWord, bottomWord, body, indexBlock, idx, List.mem_replicate]

/-- The language `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`: the words of `K_U ∪ K_V` behind a start marker,
and their reversals before an end marker. -/
def pcpInfixLanguage (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  (fun w => .inr .left :: w) '' pcpPrefixLanguage P ∪
    (fun w => (.inr .right :: w).reverse) '' pcpPrefixLanguage P

private theorem prefix_of_cons_infix_cons {m : α ⊕ Mark} {a b : List (α ⊕ Mark)} (hb : m ∉ b)
    (h : (m :: a) <:+: (m :: b)) : a <+: b := by
  obtain ⟨s, t, h⟩ := h
  rcases s with _ | ⟨c, s⟩
  · exact ⟨t, by simpa using h⟩
  · simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ by simp) hb

theorem isInfixFree_pcpInfixLanguage {P : List (Domino α)} (hP : ¬Solvable P) :
    IsInfixFree (pcpInfixLanguage P) := by
  have hpf := (isPrefixFree_pcpPrefixLanguage_iff P).mpr hP
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hxy
  · rw [hpf a ha b hb (prefix_of_cons_infix_cons (end_markers_notMem hb).1 hxy)]
  · exact absurd (hxy.subset List.mem_cons_self) (by simpa using (end_markers_notMem hb).1)
  · exact absurd (hxy.subset (by simp : (.inr .right : α ⊕ Mark) ∈ (.inr .right :: a).reverse))
      (by simpa using (end_markers_notMem hb).2)
  · rw [hpf a ha b hb (prefix_of_cons_infix_cons (end_markers_notMem hb).2
      (by simpa using hxy.reverse))]

theorem not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage {P : List (Domino α)}
    (hP : Solvable P) :
    ¬IsPrefixFree (pcpInfixLanguage P) ∧ ¬IsSuffixFree (pcpInfixLanguage P) := by
  obtain ⟨is, hne, heq⟩ := (solvable_iff_exists_indices P).mp hP
  have ht : topWord P is ∈ pcpPrefixLanguage P := Or.inl ⟨is, hne, rfl⟩
  have hb : bottomWord P is ∈ pcpPrefixLanguage P := Or.inr ⟨is, hne, rfl⟩
  have hpre : topWord P is <+: bottomWord P is :=
    ⟨[.inr .hash], by simp [topWord, bottomWord, body, heq]⟩
  have hne' : topWord P is ≠ bottomWord P is := fun h => by
    have := congrArg List.length h
    simp [topWord, bottomWord, body, heq] at this
  refine ⟨fun h => hne' ?_, fun h => hne' ?_⟩
  · simpa using h _ (Or.inl ⟨_, ht, rfl⟩) _ (Or.inl ⟨_, hb, rfl⟩)
      (List.prefix_cons_inj _ |>.mpr hpre)
  · simpa using h _ (Or.inr ⟨_, ht, rfl⟩) _ (Or.inr ⟨_, hb, rfl⟩)
      (List.reverse_suffix.mpr (List.prefix_cons_inj _ |>.mpr hpre))

/-- **[JurgensenKonstantinidis1997, Theorem 9.5, infix codes]** `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`
is an infix code iff the instance has no solution. -/
theorem isInfixFree_pcpInfixLanguage_iff (P : List (Domino α)) :
    IsInfixFree (pcpInfixLanguage P) ↔ ¬Solvable P :=
  ⟨fun h hP => (not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage hP).1
    fun x hx y hy hxy => h x hx y hy hxy.isInfix, isInfixFree_pcpInfixLanguage⟩

/-- **[JurgensenKonstantinidis1997, Theorem 9.5, bifix codes]** `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`
is a bifix code iff the instance has no solution. -/
theorem isBiprefix_pcpInfixLanguage_iff (P : List (Domino α)) :
    IsBiprefix (pcpInfixLanguage P) ↔ ¬Solvable P :=
  ⟨fun h hP => (not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage hP).1 h.1,
    fun hP => ⟨fun x hx y hy hxy => isInfixFree_pcpInfixLanguage hP x hx y hy hxy.isInfix,
      fun x hx y hy hxy => isInfixFree_pcpInfixLanguage hP x hx y hy hxy.isInfix⟩⟩

/-- **[JurgensenKonstantinidis1997, Theorem 9.5, `4`-ps-codes]** `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`
is a prefix code or a suffix code (that is, a `4`-ps-code) iff the instance has no solution. -/
theorem isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff (P : List (Domino α)) :
    IsPrefixFree (pcpInfixLanguage P) ∨ IsSuffixFree (pcpInfixLanguage P) ↔ ¬Solvable P :=
  ⟨fun h hP => (not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage hP).elim
    fun h₁ h₂ => h.elim h₁ h₂, fun hP => Or.inl ((isBiprefix_pcpInfixLanguage_iff P).mpr hP).1⟩

/-- **[JurgensenKonstantinidis1997, Theorem 9.5]** Being an infix code is undecidable. -/
theorem not_computablePred_isInfixFree_pcpInfixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsInfixFree (pcpInfixLanguage P) :=
  not_computablePred_of_iff hab isInfixFree_pcpInfixLanguage_iff

/-- **[JurgensenKonstantinidis1997, Theorem 9.5]** Being a bifix code is undecidable. -/
theorem not_computablePred_isBiprefix_pcpInfixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsBiprefix (pcpInfixLanguage P) :=
  not_computablePred_of_iff hab isBiprefix_pcpInfixLanguage_iff

/-- **[JurgensenKonstantinidis1997, Theorem 9.5]** Being a `4`-ps-code, that is, a prefix code or
a suffix code, is undecidable. -/
theorem not_computablePred_isPrefixFree_or_isSuffixFree_pcpInfixLanguage [Primcodable α]
    {a b : α} (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) =>
      IsPrefixFree (pcpInfixLanguage P) ∨ IsSuffixFree (pcpInfixLanguage P) :=
  not_computablePred_of_iff hab isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff

end Cslib.Language.PCPCode
