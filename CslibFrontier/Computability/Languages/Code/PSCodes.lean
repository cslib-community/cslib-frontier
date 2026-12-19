/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Mathlib.Data.Finset.Card

/-!
# `n`-ps-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 550–551], following Ito,
Jürgensen, Shyr and Thierrin, call a language an *`n`-ps-code* if each of its subsets with at most
`n` elements is a prefix code or a suffix code. Unlike the hierarchy of `n`-codes, this hierarchy
collapses:

* `isNPSCode_iff_of_four_le`: for `n ≥ 4` the `n`-ps-codes are exactly the languages that are
  prefix codes or suffix codes, `𝓛_{4-ps} = 𝓛_p ∪ 𝓛_s`;
* `IsNPSCode.exists_prefix_suffix_decomposition`: every `3`-ps-code is the disjoint union of a
  prefix code and a suffix code;
* `isNPSCode_two_iff`: a language is a `2`-ps-code iff no word of it is both a proper prefix and
  a proper suffix of another word of it (condition `(C_d)`);
* `IsNPSCode.two_anticommutative`: every `2`-ps-code is a `2`-code, that is, `u v ≠ v u` for
  distinct words `u`, `v` of it (condition `(C_ac)`).

The examples of the source separating these classes are formalized over `Bool` (with `0 = false`,
`1 = true`): `{0, 010}` is a `2`-code but not a `2`-ps-code, the union of the prefix code
`{10, 010}` and the suffix code `{0, 1}` is not a `2`-ps-code, and `0⁺1⁺` is a `2`-ps-code that is
not the union of a prefix code and a suffix code, hence not a `3`-ps-code. Finally
`{00, 001, 11, 011}` is a `3`-ps-code but not a `4`-ps-code.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-- A language is an *`n`-ps-code* if each of its subsets with at most `n` elements is prefix-free
or suffix-free [JurgensenKonstantinidis1997, §6, condition `(C_{n-ps})`]. -/
def IsNPSCode (n : ℕ) (L : Set (List α)) : Prop :=
  ∀ F : Finset (List α), (F : Set (List α)) ⊆ L → F.card ≤ n →
    IsPrefixFree (F : Set (List α)) ∨ IsSuffixFree (F : Set (List α))

theorem IsNPSCode.anti {m n : ℕ} (hmn : m ≤ n) {L : Set (List α)} (h : IsNPSCode n L) :
    IsNPSCode m L :=
  fun F hF hc => h F hF (hc.trans hmn)

theorem IsNPSCode.mono {n : ℕ} {L L' : Set (List α)} (h : IsNPSCode n L) (hL : L' ⊆ L) :
    IsNPSCode n L' :=
  fun F hF hc => h F (hF.trans hL) hc

theorem isNPSCode_of_isPrefixFree {n : ℕ} {L : Set (List α)} (h : IsPrefixFree L) :
    IsNPSCode n L :=
  fun _ hF _ => Or.inl fun x hx y hy => h x (hF hx) y (hF hy)

theorem isNPSCode_of_isSuffixFree {n : ℕ} {L : Set (List α)} (h : IsSuffixFree L) :
    IsNPSCode n L :=
  fun _ hF _ => Or.inr fun x hx y hy => h x (hF hx) y (hF hy)

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** For `n ≥ 4`, the `n`-ps-codes are exactly the
prefix codes and the suffix codes. -/
theorem isNPSCode_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) {L : Set (List α)} :
    IsNPSCode n L ↔ IsPrefixFree L ∨ IsSuffixFree L := by
  classical
  refine ⟨fun h => ?_, fun h => h.elim isNPSCode_of_isPrefixFree isNPSCode_of_isSuffixFree⟩
  by_contra hcon
  simp only [not_or, IsPrefixFree, IsSuffixFree, not_forall] at hcon
  obtain ⟨⟨a, ha, b, hb, hab, hne⟩, ⟨c, hc, d, hd, hcd, hne'⟩⟩ := hcon
  have hsub : (({a, b, c, d} : Finset (List α)) : Set (List α)) ⊆ L := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rcases h _ hsub ((Finset.card_le_four).trans hn) with hp | hs
  · exact hne (hp a (by simp) b (by simp) hab)
  · exact hne' (hs c (by simp) d (by simp) hcd)

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** Every `3`-ps-code is the disjoint union of a
prefix code and a suffix code: the words not comparable in the prefix order with another word
form a prefix code, and the remaining words form a suffix code. -/
theorem IsNPSCode.exists_prefix_suffix_decomposition {L : Set (List α)} (h : IsNPSCode 3 L) :
    ∃ P S : Set (List α), Disjoint P S ∧ P ∪ S = L ∧ IsPrefixFree P ∧ IsSuffixFree S := by
  classical
  let P := {u ∈ L | ∀ v ∈ L, v ≠ u → ¬u <+: v ∧ ¬v <+: u}
  refine ⟨P, L \ P, Set.disjoint_sdiff_right, Set.union_sdiff_cancel fun _ hu => hu.1,
    fun x hx y hy hxy => ?_, fun a ha b hb hab => ?_⟩
  · by_contra hne
    exact (hx.2 y hy.1 (Ne.symm hne)).1 hxy
  · by_contra hne
    have hpa : ¬a ∈ P := ha.2
    simp only [P, Set.mem_ofPred_eq, ha.1, true_and, not_forall, not_and_or, not_not] at hpa
    obtain ⟨c, hc, hca, hrel⟩ := hpa
    have hsub : (({a, b, c} : Finset (List α)) : Set (List α)) ⊆ L := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [ha.1, hb.1, hc]
    rcases h _ hsub Finset.card_le_three with hp | hs
    · rcases hrel with hac | hca'
      · exact hca (hp a (by simp) c (by simp) hac).symm
      · exact hca (hp c (by simp) a (by simp) hca')
    · exact hne (hs a (by simp) b (by simp) hab)

/-- **[JurgensenKonstantinidis1997, §6, condition `(C_d)`]** A language is a `2`-ps-code iff no
word of it is both a proper prefix and a proper suffix of another word of it. -/
theorem isNPSCode_two_iff {L : Set (List α)} :
    IsNPSCode 2 L ↔ ∀ u ∈ L, ∀ v ∈ L, u <+: v → u <:+ v → u = v := by
  classical
  constructor
  · intro h u hu v hv hp hs
    have hsub : (({u, v} : Finset (List α)) : Set (List α)) ⊆ L := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [hu, hv]
    rcases h _ hsub Finset.card_le_two with hpf | hsf
    · exact hpf u (by simp) v (by simp) hp
    · exact hsf u (by simp) v (by simp) hs
  · intro h F hF hc
    by_contra hcon
    simp only [not_or, IsPrefixFree, IsSuffixFree, not_forall] at hcon
    obtain ⟨⟨x, hx, y, hy, hxy, hne⟩, ⟨x', hx', y', hy', hxy', hne'⟩⟩ := hcon
    have hF2 : F = {x, y} := (Finset.eq_of_subset_of_card_le
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
      (hc.trans (Finset.card_pair hne).ge)).symm
    rw [hF2] at hx' hy'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact hne' rfl
    · exact hne (h x' (hF hx) y' (hF hy) hxy hxy')
    · exact hne (hxy.eq_of_length (le_antisymm hxy.length_le hxy'.length_le))
    · exact hne' rfl

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** Every `2`-ps-code is a `2`-code: distinct
words of it do not commute. -/
theorem IsNPSCode.two_anticommutative {L : Set (List α)} (h : IsNPSCode 2 L) {u v : List α}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ++ v = v ++ u) : u = v := by
  have h2 := isNPSCode_two_iff.mp h
  wlog hle : u.length ≤ v.length generalizing u v
  · exact (this hv hu huv.symm (by omega)).symm
  refine h2 u hu v hv ?_ ?_
  · exact List.prefix_of_prefix_length_le (huv ▸ List.prefix_append u v)
      (List.prefix_append v u) hle
  · exact List.suffix_of_suffix_length_le (List.suffix_append v u)
      (huv ▸ List.suffix_append u v) hle

/-! ### Examples over `Bool` -/

/-- `{0, 010}` is a `2`-code but not a `2`-ps-code. -/
theorem zero_zeroOneZero_anticommutative_not_isNPSCode :
    (∀ u ∈ ({[false], [false, true, false]} : Set (List Bool)),
      ∀ v ∈ ({[false], [false, true, false]} : Set (List Bool)), u ++ v = v ++ u → u = v) ∧
    ¬IsNPSCode 2 ({[false], [false, true, false]} : Set (List Bool)) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  · have := isNPSCode_two_iff.mp h [false] (by simp) [false, true, false] (by simp)
      (by decide) (by decide)
    simp at this

/-- The union of the prefix code `{10, 010}` and the suffix code `{0, 1}` is not a
`2`-ps-code. -/
theorem prefix_union_suffix_not_isNPSCode :
    IsPrefixFree ({[true, false], [false, true, false]} : Set (List Bool)) ∧
    IsSuffixFree ({[false], [true]} : Set (List Bool)) ∧
    ¬IsNPSCode 2 (({[true, false], [false, true, false]} : Set (List Bool)) ∪
      {[false], [true]}) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [IsPrefixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  · simp only [IsSuffixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  · have := isNPSCode_two_iff.mp h [false] (by simp) [false, true, false] (by simp)
      (by decide) (by decide)
    simp at this

/-- The language `0⁺1⁺ = {0^m 1^n | m, n ≥ 1}` over `Bool`. -/
def zeroPlusOnePlus : Set (List Bool) :=
  {w | ∃ m n, 0 < m ∧ 0 < n ∧ w = List.replicate m false ++ List.replicate n true}

private theorem prefix_replicate_append {a b : α} (hab : a ≠ b) {m n p q : ℕ} (hn : 0 < n)
    (hq : 0 < q) (h : List.replicate m a ++ List.replicate n b <+: List.replicate p a ++
      List.replicate q b) : m = p ∧ n ≤ q := by
  obtain ⟨t, ht⟩ := h
  rcases lt_trichotomy m p with hmp | rfl | hpm
  · have := congrArg (·[m]?) ht
    exact (hab (by simpa [List.getElem?_append, hmp, hn] using this.symm)).elim
  · simp only [List.append_assoc, List.append_cancel_left_eq] at ht
    have := congrArg List.length ht
    simp only [List.length_append, List.length_replicate] at this
    exact ⟨rfl, by omega⟩
  · have := congrArg (·[p]?) ht
    exact (hab (by simpa [List.getElem?_append, hpm, hq] using this)).elim

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** `0⁺1⁺` is a `2`-ps-code. -/
theorem isNPSCode_two_zeroPlusOnePlus : IsNPSCode 2 zeroPlusOnePlus := by
  refine isNPSCode_two_iff.mpr ?_
  rintro _ ⟨m, n, hm, hn, rfl⟩ _ ⟨p, q, hp, hq, rfl⟩ hpre hsuf
  obtain ⟨rfl, -⟩ := prefix_replicate_append Bool.false_ne_true hn hq hpre
  rw [← List.reverse_prefix] at hsuf
  simp only [List.reverse_append, List.reverse_replicate] at hsuf
  obtain ⟨rfl, -⟩ := prefix_replicate_append (Bool.false_ne_true).symm hm hp hsuf
  rfl

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** `0⁺1⁺` is not the union of a prefix code and a
suffix code. -/
theorem not_exists_prefix_suffix_decomposition_zeroPlusOnePlus :
    ¬∃ P S : Set (List Bool), P ∪ S = zeroPlusOnePlus ∧ IsPrefixFree P ∧ IsSuffixFree S := by
  rintro ⟨P, S, hPS, hP, hS⟩
  have hw : ∀ a b, 0 < a → 0 < b →
      List.replicate a false ++ List.replicate b true ∈ P ∨
        List.replicate a false ++ List.replicate b true ∈ S := fun a b ha hb => by
    rw [← Set.mem_union, hPS]
    exact ⟨a, b, ha, hb, rfl⟩
  have np : ∀ x y, x ∈ P → y ∈ P → x <+: y → x ≠ y → False :=
    fun x y hx hy hxy hne => hne (hP x hx y hy hxy)
  have ns : ∀ x y, x ∈ S → y ∈ S → x <:+ y → x ≠ y → False :=
    fun x y hx hy hxy hne => hne (hS x hx y hy hxy)
  rcases hw 1 1 (by decide) (by decide) with h11 | h11
  · have h12 := (hw 1 2 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h11 h (by decide) (by decide)
    have h22 := (hw 2 2 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h12 h (by decide) (by decide)
    have h21 := (hw 2 1 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h h22 (by decide) (by decide)
    have h32 := (hw 3 2 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h12 h (by decide) (by decide)
    have h31 := (hw 3 1 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h h32 (by decide) (by decide)
    exact ns _ _ h21 h31 (by decide) (by decide)
  · have h21 := (hw 2 1 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h11 h (by decide) (by decide)
    have h22 := (hw 2 2 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h21 h (by decide) (by decide)
    have h12 := (hw 1 2 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h h22 (by decide) (by decide)
    have h23 := (hw 2 3 (by decide) (by decide)).resolve_left fun h =>
      np _ _ h21 h (by decide) (by decide)
    have h13 := (hw 1 3 (by decide) (by decide)).resolve_right fun h =>
      ns _ _ h h23 (by decide) (by decide)
    exact np _ _ h12 h13 (by decide) (by decide)

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** `0⁺1⁺` is a `2`-ps-code but not a
`3`-ps-code, so `𝓛_{3-ps} ⊊ 𝓛_{2-ps}`. -/
theorem not_isNPSCode_three_zeroPlusOnePlus : ¬IsNPSCode 3 zeroPlusOnePlus := fun h => by
  obtain ⟨P, S, -, hPS, hP, hS⟩ := h.exists_prefix_suffix_decomposition
  exact not_exists_prefix_suffix_decomposition_zeroPlusOnePlus ⟨P, S, hPS, hP, hS⟩

/-- The language `{00, 001, 11, 011}`: one prefix pair and one disjoint suffix pair. -/
def psExample : Set (List Bool) :=
  {[false, false], [false, false, true], [true, true], [false, true, true]}

private theorem psExample_prefix : ∀ x ∈ psExample, ∀ y ∈ psExample, x <+: y →
    x = y ∨ (x = [false, false] ∧ y = [false, false, true]) := by
  simp only [psExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide

private theorem psExample_suffix : ∀ x ∈ psExample, ∀ y ∈ psExample, x <:+ y →
    x = y ∨ (x = [true, true] ∧ y = [false, true, true]) := by
  simp only [psExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide

/-- **[JurgensenKonstantinidis1997, §6, p. 551]** `{00, 001, 11, 011}` is a `3`-ps-code but
not a `4`-ps-code, so `𝓛_{4-ps} ⊊ 𝓛_{3-ps}`. -/
theorem isNPSCode_three_psExample_and_not_four :
    IsNPSCode 3 psExample ∧ ¬IsNPSCode 4 psExample := by
  classical
  refine ⟨fun F hF hc => ?_, fun h => ?_⟩
  · by_cases hp : [false, false] ∈ F ∧ [false, false, true] ∈ F
    · refine Or.inr fun x hx y hy hxy => ?_
      rcases psExample_suffix x (hF hx) y (hF hy) hxy with h | ⟨rfl, rfl⟩
      · exact h
      · have hsub : ({[false, false], [false, false, true], [true, true],
            [false, true, true]} : Finset (List Bool)) ⊆ F := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          exacts [hp.1, hp.2, hx, hy]
        have := (Finset.card_le_card hsub).trans hc
        simp at this
    · refine Or.inl fun x hx y hy hxy => ?_
      rcases psExample_prefix x (hF hx) y (hF hy) hxy with h | ⟨rfl, rfl⟩
      · exact h
      · exact absurd ⟨hx, hy⟩ hp
  · rcases (isNPSCode_iff_of_four_le le_rfl).mp h with hp | hs
    · have := hp [false, false] (by simp [psExample]) [false, false, true]
        (by simp [psExample]) (by decide)
      simp at this
    · have := hs [true, true] (by simp [psExample]) [false, true, true]
        (by simp [psExample]) (by decide)
      simp at this

end Cslib.Language
