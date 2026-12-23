/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SolidOmega

/-!
# Error decompositions of left- and bi-infinite words over solid codes

An *error decomposition* of a word over a language `K` of nonempty words is a factorization
into codewords of `K` and segments that contain no word of `K` as an infix
[JurgensenKonstantinidis1997, §11, pp. 585–586]. Theorem 11.2 (pp. 586–587) states that over a
solid code every `η`-word, `η ≤ ζ`, has a unique error decomposition up to equivalence.
`CslibFrontier.Computability.Languages.Code.Solid` and
`CslibFrontier.Computability.Languages.Code.SolidOmega` prove it for finite and right-infinite
words. This module adds the remaining cases.

* **Theorem 11.2, `η = −ω`** (p. 587, "settled by duality"): a left-infinite word `⋯ a₂ a₁ a₀` is
  stored, read from right to left, as the ω-sequence `a₀ a₁ a₂ ⋯`, as for (−ω)-codes
  (`IsNegOmegaCode`). Read from right to left, its error decompositions over `K` are those of the
  ω-sequence over the reversal of `K` (`avoidsInfixes_reverse_iff`), and the reversal of a solid
  code is a solid code (`IsSolid.reverse`). This gives
  `IsSolid.existsUnique_negOmegaErrorDecomposition`.
* **Theorem 11.2, `η = ζ`** (pp. 586–587): a bi-infinite word is a map `y : ℤ → α`. Up to
  equivalence (a shift of the indices), an error decomposition of `y` is determined by the
  positions of its codewords, since its segments are the gaps between them. We therefore
  describe it by the set `D` of pairs `(a, k)` of a codeword `k ∈ K` and the position `a` at
  which it occurs in `y` (`IsZetaErrorDecomposition`). This description covers uniformly all
  shapes of decompositions: on either side there may be infinitely many codewords or an
  infinite segment. Over a solid code, two occurrences of codewords that share a position
  coincide (`IsInfixFree.eq_of_occursAt`), so the unique error decomposition is the set of all
  occurrences of codewords (`IsSolid.existsUnique_zetaErrorDecomposition`).
* **Corollary 11.1** (p. 588): every solid code is a ζ-code (`IsSolid.isZetaCode`). As in the
  chapter, a ζ-factorization into codewords is an error decomposition
  (`isZetaErrorDecomposition_of_mem_zetaFactorizations`), so by Theorem 11.2 the codeword
  positions of any two ζ-factorizations of the same word agree, and the factorizations differ by
  a shift of the indices.

The chapter's proof for `η = ζ` works with alternating factorizations into codewords and segments
indexed by `ζ`; it does not treat bi-infinite words with only finitely many codewords on one side,
which the positional description includes.

## Main definitions

* `Cslib.Language.OccursAt`: a word occurs in a bi-infinite word at a given position.
* `Cslib.Language.IsZetaErrorDecomposition`: an error decomposition of a bi-infinite word, given by
  the positions of its codewords.
* `Cslib.Language.zetaStart`: the position at which the word `φ i` starts in `zetaFlatten φ`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*} {K : Set (List α)}

/-! ### Left-infinite words, by duality -/

/-- A word avoids the infixes of the reversal of `K` iff its reversal avoids those of `K`. -/
theorem avoidsInfixes_reverse_iff {u : List α} :
    AvoidsInfixes (Language.reverse K) u ↔ AvoidsInfixes K u.reverse := by
  constructor
  · intro h v hv hinf
    exact h v.reverse (show v.reverse.reverse ∈ K by rwa [List.reverse_reverse])
      (by simpa using List.reverse_infix.mpr hinf)
  · intro h v hv hinf
    exact h v.reverse hv (List.reverse_infix.mpr hinf)

/-- The reversal of a solid code is a solid code. -/
theorem IsSolid.reverse (hK : IsSolid K) : IsSolid (Language.reverse K) := by
  refine ⟨fun h => hK.1 h,
    (isInfixFree_reverse_iff K).mpr hK.2.1, ?_⟩
  intro u₁ u₂ u₃ h₁ h₂ h₃ h₁₂ h₂₃
  exact hK.2.2 u₃.reverse u₂.reverse u₁.reverse (by simpa using h₃) (by simpa using h₂)
    (by simpa using h₁) (by have h : (u₂ ++ u₃).reverse ∈ K := h₂₃; rwa [List.reverse_append] at h)
    (by have h : (u₁ ++ u₂).reverse ∈ K := h₁₂; rwa [List.reverse_append] at h)

/-- **Jürgensen–Konstantinidis, Theorem 11.2 (η = −ω), by duality.** Over a solid code `K`,
every left-infinite word has exactly one error decomposition. The left-infinite word
`⋯ a₂ a₁ a₀` is given, read from right to left, as `s = a₀ a₁ a₂ ⋯`; its error decomposition
`⋯ u₂ k₂ u₁ k₁ u₀`, read from right to left, is an error decomposition of `s` over the reversal of
`K`, whose segments and codewords are the reversals `uᵢʳ` and `kᵢʳ` (`avoidsInfixes_reverse_iff`,
`Language.mem_reverse`). -/
theorem IsSolid.existsUnique_negOmegaErrorDecomposition [Inhabited α] (hK : IsSolid K)
    (s : ωSequence α) :
    ∃! d : OmegaErrorDecomposition α, d.IsValid (Language.reverse K) ∧ d.word = s :=
  hK.reverse.existsUnique_omegaErrorDecomposition s

/-! ### Bi-infinite words -/

/-- The word `u` occurs in the bi-infinite word `y` at position `a`. -/
def OccursAt (y : ℤ → α) (a : ℤ) (u : List α) : Prop :=
  ∀ m (hm : m < u.length), y (a + m) = u[m]

/-- If `u` occurs at `a` and `v` at `a + d`, and `d + |v| ≤ |u|`, then `v` is an infix of `u`. -/
private theorem infix_of_occursAt {y : ℤ → α} {a : ℤ} {d : ℕ} {u v : List α}
    (hu : OccursAt y a u) (hv : OccursAt y (a + d) v) (h : d + v.length ≤ u.length) :
    v <:+: u := by
  have : v = (u.drop d).take v.length := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_take]; omega)
      fun m h₁ h₂ => ?_
    rw [← hv m h₁, List.getElem_take, List.getElem_drop, ← hu (d + m) (by omega)]
    congr 1
    omega
  rw [this]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Two occurrences of words of an overlap-free infix code, the second starting within the
first, start at the same position. -/
private theorem eq_of_occursAt_of_le (hi : IsInfixFree K) (ho : IsOverlapFree K) {y : ℤ → α}
    {a : ℤ} {d : ℕ} {u v : List α} (hu : u ∈ K) (hv : v ∈ K) (hau : OccursAt y a u)
    (hbv : OccursAt y (a + d) v) (hd : d < u.length) : d = 0 ∧ u = v := by
  by_cases hlen : d + v.length ≤ u.length
  · have := hi v hv u hu (infix_of_occursAt hau hbv hlen)
    subst this
    exact ⟨by omega, rfl⟩
  push Not at hlen
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · have hv' : OccursAt y (a + (0 : ℕ)) v := hbv
    have hau' : OccursAt y (a + (0 : ℕ) + (0 : ℕ)) u := by simpa using hau
    have := hi u hu v hv (infix_of_occursAt (by simpa using hv') hau' (by omega))
    exact ⟨rfl, this⟩
  · exfalso
    have h₂ : u.drop d = v.take (u.length - d) := by
      refine List.ext_getElem (by simp only [List.length_drop, List.length_take]; omega)
        fun m h₁ _ => ?_
      have hm : m < u.length - d := by simpa using h₁
      rw [List.getElem_drop, List.getElem_take, ← hau (d + m) (by omega), ← hbv m (by omega)]
      congr 1
      omega
    refine ho (u.take d) (u.drop d) (v.drop (u.length - d)) ?_ ?_ ?_ ?_ ?_
    · exact List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    · exact List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    · exact List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    · rwa [List.take_append_drop]
    · rwa [h₂, List.take_append_drop]

/-- In an overlap-free infix code, two occurrences of codewords in a bi-infinite word that share a
position coincide. -/
theorem IsInfixFree.eq_of_occursAt (hi : IsInfixFree K) (ho : IsOverlapFree K) {y : ℤ → α}
    {a b : ℤ} {u v : List α} (hu : u ∈ K) (hv : v ∈ K) (hau : OccursAt y a u)
    (hbv : OccursAt y b v) (hab : a < b + v.length) (hba : b < a + u.length) :
    a = b ∧ u = v := by
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Int.exists_add_of_le h
    obtain ⟨hd, rfl⟩ := eq_of_occursAt_of_le hi ho hu hv hau hbv (by omega)
    exact ⟨by simp [hd], rfl⟩
  · obtain ⟨d, rfl⟩ := Int.exists_add_of_le h
    obtain ⟨hd, rfl⟩ := eq_of_occursAt_of_le hi ho hv hu hbv hau (by omega)
    exact ⟨by simp [hd], rfl⟩

/-- An *error decomposition* of the bi-infinite word `y` over `K` [JurgensenKonstantinidis1997,
§11, pp. 585–586], up to equivalence, given by the positions of its codewords: a set `D` of
pairs `(a, k)` of a codeword `k ∈ K` occurring in `y` at position `a`, no two of them
overlapping, such that every occurrence of a word of `K` in `y` meets one of them, so that no
segment between the codewords of `D` contains a word of `K` as an infix. `D` is taken relative
to the fixed representative `y`: each `D` determines one decomposition class, and for periodic `y`
one class can correspond to several sets `D`, so uniqueness of `D` is at least as strong as the
chapter's uniqueness up to equivalence. -/
def IsZetaErrorDecomposition (K : Set (List α)) (y : ℤ → α) (D : Set (ℤ × List α)) : Prop :=
  (∀ p ∈ D, p.2 ∈ K ∧ OccursAt y p.1 p.2) ∧
    (∀ p ∈ D, ∀ p' ∈ D, p.1 < p'.1 + p'.2.length → p'.1 < p.1 + p.2.length → p = p') ∧
    ∀ a v, v ∈ K → OccursAt y a v → ∃ p ∈ D, a < p.1 + p.2.length ∧ p.1 < a + v.length

/-- **Jürgensen–Konstantinidis, Theorem 11.2 (η = ζ).** Over a solid code, every bi-infinite word
has exactly one error decomposition up to equivalence: the set of all occurrences of codewords.
The proof is our own positional argument, not the chapter's alternating-factorization proof. -/
theorem IsSolid.existsUnique_zetaErrorDecomposition (hK : IsSolid K) (y : ℤ → α) :
    ∃! D, IsZetaErrorDecomposition K y D := by
  have hne : ∀ v ∈ K, 0 < v.length := fun v hv =>
    List.length_pos_iff.mpr fun h => hK.1 (h ▸ hv)
  refine ⟨{p | p.2 ∈ K ∧ OccursAt y p.1 p.2}, ⟨fun p hp => hp, ?_, ?_⟩, ?_⟩
  · intro p hp p' hp' h₁ h₂
    obtain ⟨h, h'⟩ := hK.2.1.eq_of_occursAt hK.2.2 hp.1 hp'.1 hp.2 hp'.2 h₁ h₂
    exact Prod.ext h h'
  · intro a v hv hav
    have := hne v hv
    exact ⟨(a, v), ⟨hv, hav⟩, show a < a + v.length by omega, show a < a + v.length by omega⟩
  · rintro D ⟨hD₁, -, hD₃⟩
    refine Set.Subset.antisymm hD₁ fun p hp => ?_
    obtain ⟨p', hp', h₁, h₂⟩ := hD₃ p.1 p.2 hp.1 hp.2
    obtain ⟨h, h'⟩ := hK.2.1.eq_of_occursAt hK.2.2 hp.1 (hD₁ p' hp').1 hp.2 (hD₁ p' hp').2 h₁ h₂
    exact (Prod.ext h h') ▸ hp'

/-! ### ζ-factorizations are error decompositions -/

/-- The position at which the word `φ i` starts in the bi-infinite concatenation `zetaFlatten φ`:
`φ 0` starts at `0`, and each `φ (i + 1)` right after `φ i` (`zetaStart_add_one`). -/
def zetaStart (φ : ℤ → List α) : ℤ → ℤ
  | .ofNat n => (⟨fun k => φ k⟩ : ωSequence (List α)).cumLen n
  | .negSucc n => -((⟨fun k => (φ (.negSucc k)).reverse⟩ : ωSequence (List α)).cumLen (n + 1))

/-- The word `φ 0` starts at position `0`. -/
theorem zetaStart_zero (φ : ℤ → List α) : zetaStart φ 0 = 0 := rfl

/-- The word `φ (i + 1)` starts right after `φ i`. -/
theorem zetaStart_add_one (φ : ℤ → List α) (i : ℤ) :
    zetaStart φ (i + 1) = zetaStart φ i + (φ i).length := by
  rcases i with n | _ | n
  · change ((⟨fun k => φ k⟩ : ωSequence (List α)).cumLen (n + 1) : ℤ) = _
    simp [cumLen_succ, zetaStart]
  · change (0 : ℤ) = -(((0 : ℕ) + ((φ (.negSucc 0)).reverse.length : ℕ) : ℕ) : ℤ) + _
    simp
  · change -(((⟨fun k => (φ (.negSucc k)).reverse⟩ : ωSequence (List α)).cumLen (n + 1) : ℕ) : ℤ) =
      -(((⟨fun k => (φ (.negSucc k)).reverse⟩ : ωSequence (List α)).cumLen (n + 1) +
        (φ (.negSucc (n + 1))).reverse.length : ℕ) : ℤ) + _
    simp

/-- The word `φ i` occurs in `zetaFlatten φ` at position `zetaStart φ i`. -/
theorem occursAt_zetaStart [Inhabited α] {φ : ℤ → List α} (hφ : ∀ i, φ i ≠ []) (i : ℤ) :
    OccursAt (zetaFlatten φ) (zetaStart φ i) (φ i) := by
  intro m hm
  rcases i with n | n
  · have hpos : ∀ k, 0 < ((⟨fun k => φ k⟩ : ωSequence (List α)) k).length :=
      fun k => List.length_pos_iff.mpr (hφ k)
    exact flatten_get_add (⟨fun k => φ k⟩ : ωSequence (List α)) hm hpos
  · set L : ωSequence (List α) := ⟨fun k => (φ (.negSucc k)).reverse⟩
    have hpos : ∀ k, 0 < (L k).length := fun k => by
      simpa [L, List.length_pos_iff] using hφ _
    have hlen : (L n).length = (φ (.negSucc n)).length := by simp [L]
    have hz : zetaStart φ (.negSucc n) = -((L.cumLen n + (L n).length : ℕ) : ℤ) := rfl
    have hq : zetaStart φ (.negSucc n) + m =
        Int.negSucc (L.cumLen n + ((φ (.negSucc n)).length - 1 - m)) := by
      rw [hz, hlen]
      omega
    rw [hq]
    change L.flatten _ = _
    rw [flatten_get_add L (by omega) hpos]
    change (φ (.negSucc n)).reverse[(φ (.negSucc n)).length - 1 - m]'(by
      rw [List.length_reverse]; omega) = _
    rw [List.getElem_reverse]
    congr 1
    omega

/-- Every position of `zetaFlatten φ` lies in one of the words `φ i`. -/
theorem exists_zetaStart_le {φ : ℤ → List α} (hφ : ∀ i, φ i ≠ []) (q : ℤ) :
    ∃ i, zetaStart φ i ≤ q ∧ q < zetaStart φ i + (φ i).length := by
  rcases q with t | t
  · set R : ωSequence (List α) := ⟨fun k => φ k⟩
    have hm := cumLen_strictMono (ls := R) fun k => List.length_pos_iff.mpr (hφ k)
    have h₁ := Nat.segment_lower_bound hm rfl t
    have h₂ := Nat.segment_upper_bound hm rfl t
    generalize Nat.segment R.cumLen t = s at h₁ h₂
    have hz : zetaStart φ (s : ℤ) = (R.cumLen s : ℤ) := rfl
    have hlen : (R s).length = (φ (s : ℤ)).length := rfl
    rw [cumLen_succ, hlen] at h₂
    refine ⟨s, ?_, ?_⟩ <;> simp only [hz, Int.ofNat_eq_natCast] <;> omega
  · set L : ωSequence (List α) := ⟨fun k => (φ (.negSucc k)).reverse⟩
    have hm := cumLen_strictMono (ls := L) fun k => by
      simpa [L, List.length_pos_iff] using hφ _
    have h₁ := Nat.segment_lower_bound hm rfl t
    have h₂ := Nat.segment_upper_bound hm rfl t
    generalize Nat.segment L.cumLen t = s at h₁ h₂
    have hlen : (L s).length = (φ (.negSucc s)).length := by simp [L]
    have hz : zetaStart φ (.negSucc s) = -((L.cumLen s + (L s).length : ℕ) : ℤ) := rfl
    rw [cumLen_succ, hlen] at h₂
    rw [hlen] at hz
    refine ⟨.negSucc s, ?_, ?_⟩ <;> simp only [hz] <;> omega

/-- For nonempty words, the start positions increase strictly. -/
theorem strictMono_zetaStart {φ : ℤ → List α} (hφ : ∀ i, φ i ≠ []) : StrictMono (zetaStart φ) :=
  strictMono_int_of_lt_succ fun i => by
    rw [zetaStart_add_one]
    have := List.length_pos_iff.mpr (hφ i)
    omega

/-- A ζ-factorization `φ` of `y` over a language of nonempty words, with `zetaFlatten φ` the shift
of `y` by `j`, is an error decomposition of `y` with no segments: its codewords `φ i` occur at the
positions `j + zetaStart φ i`. -/
theorem isZetaErrorDecomposition_of_mem_zetaFactorizations [Inhabited α] (hK : [] ∉ K)
    {y : ℤ → α} {φ : ℤ → List α} {j : ℤ} (hφK : ∀ i, φ i ∈ K)
    (hj : ∀ i, zetaFlatten φ i = y (j + i)) :
    IsZetaErrorDecomposition K y (Set.range fun i => (j + zetaStart φ i, φ i)) := by
  have hφ : ∀ i, φ i ≠ [] := fun i h => hK (h ▸ hφK i)
  have hocc : ∀ i, OccursAt y (j + zetaStart φ i) (φ i) := fun i m hm => by
    rw [add_assoc, ← hj, occursAt_zetaStart hφ i m hm]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨hφK i, hocc i⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h₁ h₂
    simp only at h₁ h₂
    -- The words `φ i` occupy consecutive, disjoint intervals.
    have hle : ∀ i i', i < i' → zetaStart φ i + (φ i).length ≤ zetaStart φ i' := fun i i' h => by
      rw [← zetaStart_add_one]
      exact (strictMono_zetaStart hφ).monotone (Int.add_one_le_iff.mpr h)
    rcases lt_trichotomy i i' with h | rfl | h
    · have := hle i i' h; omega
    · rfl
    · have := hle i' i h; omega
  · intro a v hv _
    obtain ⟨i, h₁, h₂⟩ := exists_zetaStart_le hφ (a - j)
    have := List.length_pos_iff.mpr fun h => hK (h ▸ hv)
    exact ⟨_, ⟨i, rfl⟩, by simp only; omega, by simp only; omega⟩

/-- **Jürgensen–Konstantinidis, Corollary 11.1.** Every solid code is a ζ-code: a ζ-factorization
is an error decomposition, so by Theorem 11.2 two ζ-factorizations of the same bi-infinite word
place the same codewords at the same positions, and they differ by a shift of the indices. -/
theorem IsSolid.isZetaCode [Inhabited α] (hK : IsSolid K) : IsZetaCode K := by
  refine ⟨hK.1, fun y φ ⟨hφK, j, hj⟩ φ' ⟨hφK', j', hj'⟩ => ?_⟩
  have hφ' : ∀ i, φ' i ≠ [] := fun i h => hK.1 (h ▸ hφK' i)
  have hD := (hK.existsUnique_zetaErrorDecomposition y).unique
    (isZetaErrorDecomposition_of_mem_zetaFactorizations hK.1 hφK hj)
    (isZetaErrorDecomposition_of_mem_zetaFactorizations hK.1 hφK' hj')
  -- Every codeword of `φ` is a codeword of `φ'` at the same position.
  have hmem : ∀ n, ∃ k, j' + zetaStart φ' k = j + zetaStart φ n ∧ φ' k = φ n := fun n => by
    have : (j + zetaStart φ n, φ n) ∈ Set.range fun i => (j' + zetaStart φ' i, φ' i) :=
      hD ▸ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨k, (Prod.ext_iff.mp hk).1, (Prod.ext_iff.mp hk).2⟩
  have hinj := (strictMono_zetaStart hφ').injective
  obtain ⟨k₀, hk₀, hk₀φ⟩ := hmem 0
  have key : ∀ n, j' + zetaStart φ' (k₀ + n) = j + zetaStart φ n ∧ φ' (k₀ + n) = φ n := by
    intro n
    induction n using Int.inductionOn' (b := 0) with
    | zero => simpa using ⟨hk₀, hk₀φ⟩
    | succ n _ ih =>
      obtain ⟨k, hk, hkφ⟩ := hmem (n + 1)
      have e₁ := zetaStart_add_one φ n
      have e₂ := zetaStart_add_one φ' (k₀ + n)
      rw [ih.2] at e₂
      have : zetaStart φ' k = zetaStart φ' (k₀ + n + 1) := by omega
      rw [← add_assoc, ← hinj this]
      exact ⟨hk, hkφ⟩
    | pred n _ ih =>
      obtain ⟨k, hk, hkφ⟩ := hmem (n - 1)
      have h := zetaStart_add_one φ (n - 1)
      have h' := zetaStart_add_one φ' k
      rw [sub_add_cancel] at h
      have : zetaStart φ' (k + 1) = zetaStart φ' (k₀ + n) := by rw [hkφ] at h'; omega
      have hk' := hinj this
      rw [show k₀ + (n - 1) = k by omega]
      exact ⟨hk, hkφ⟩
  exact ⟨k₀, fun i => ((key i).2).symm⟩

end Cslib.Language
