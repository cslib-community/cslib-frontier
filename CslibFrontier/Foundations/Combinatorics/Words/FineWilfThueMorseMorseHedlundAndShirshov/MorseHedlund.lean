/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Morse–Hedlund Factor-Complexity Dichotomy

Strictly zero-`Real`, zero-`Complex`, and completely computable definitions for eventual periodicity
of infinite words together with M. Morse and G. A. Hedlund's (1940) factor-complexity dichotomy.

## Main definitions

* `Cslib.Combinatorics.Words.IsEventuallyPeriodic`: eventual periodicity of an infinite word
  `w : ℕ → α` (`∃ N p, 1 ≤ p ∧ ∀ i ≥ N, w (i + p) = w i`).

## Main results

* `Cslib.Combinatorics.Words.morse_hedlund_eventuallyPeriodic_iff`: an infinite word `w : ℕ → α`
  is eventually periodic iff some length `n` has a factor cover `S : Finset (List α)` with
  `S.card ≤ n`; equivalently, every aperiodic word has at least `n + 1` distinct factors of every
  length `n`.
* `Cslib.Combinatorics.Words.isEventuallyPeriodic_iff_factorComplexity_bounded`: an infinite word
  is eventually periodic iff its subword complexity is bounded (Choffrut–Karhumäki, Corollary 9.1).
* `Cslib.Combinatorics.Words.succ_le_card_of_factorComplexity_unbounded`: unbounded subword
  complexity is at least `n + 1` at every length `n` (Choffrut–Karhumäki, Theorem 9.1).
* `Cslib.Combinatorics.Words.isInfWordFactor_wordPow_of_isEventuallyPeriodic`: every eventually
  periodic word contains a nonempty `k`-th power `wordPow u k` for every `k : ℕ`.

## Implementation notes

* The shared period-multiple shift lemma `isEventuallyPeriodic_shift_mul` is factored once and
  reused in both directions of eventual periodicity (the forward direction of Morse–Hedlund and
  the periodic power witness `isInfWordFactor_wordPow_of_isEventuallyPeriodic`). The forward
  direction goes through the private factor-window lemma (every length-`n` factor starts below
  `N + p`), which also gives the bounded-complexity half of Corollary 9.1.
* The reverse direction of Morse–Hedlund locates a complexity plateau `|(F k)| = |(F (k + 1))|`,
  concludes right-uniqueness via `Finset.injOn_of_card_image_eq`, and applies the pigeonhole
  principle on `Fin ((F k).card + 1) → F k`.

## References

* M. Morse, G. A. Hedlund, *Symbolic dynamics II: Sturmian trajectories*, *Amer. J. Math.* 62
  (1940)
* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Chapter 6, §9.1][ChoffrutKarhumaki1997]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

universe u

section MorseHedlund

variable {α : Type u}

/-- An infinite word `w : ℕ → α` is eventually periodic if there exist a preperiod `N : ℕ` and a
period `p ≥ 1` such that `w (i + p) = w i` for all `i ≥ N`. -/
@[expose] def IsEventuallyPeriodic (w : ℕ → α) : Prop :=
  ∃ N p : ℕ, 1 ≤ p ∧ ∀ i : ℕ, N ≤ i → w (i + p) = w i

/-- Iterating an eventual period `p` from position `t ≥ N` shifts by any multiple `k * p`. -/
private theorem isEventuallyPeriodic_shift_mul {w : ℕ → α} {N p : ℕ}
    (hper : ∀ i : ℕ, N ≤ i → w (i + p) = w i) :
    ∀ (k t : ℕ), N ≤ t → w (t + k * p) = w t
  | 0, t, _ => by simp
  | k + 1, t, ht => by
    have h1 : t + (k + 1) * p = (t + k * p) + p := by ring
    rw [h1, hper (t + k * p) (by omega), isEventuallyPeriodic_shift_mul hper k t ht]

/-- For every length `n`, the length-`n` factors of a word with preperiod `N` and period `p`
all start below `N + p`: each lies in the image of `Finset.range (N + p)`. -/
private theorem wordSlice_mem_image_range_of_period [DecidableEq α] {w : ℕ → α} {N p : ℕ}
    (hp : 1 ≤ p) (hper : ∀ i : ℕ, N ≤ i → w (i + p) = w i) (n i : ℕ) :
    wordSlice w i n ∈ (Finset.range (N + p)).image fun j => wordSlice w j n := by
  by_cases hi : i < N + p
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  · set i₀ := N + (i - N) % p
    have hi₀_lt : i₀ < N + p := by
      have := Nat.mod_lt (i - N) (by omega : 0 < p)
      omega
    refine Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀_lt, ?_⟩
    refine wordSlice_ext fun t _ => ?_
    have hdiv : i + t = (i₀ + t) + ((i - N) / p) * p := by
      have h := Nat.div_add_mod (i - N) p
      have hmul : p * ((i - N) / p) = ((i - N) / p) * p := Nat.mul_comm _ _
      omega
    rw [hdiv, isEventuallyPeriodic_shift_mul hper ((i - N) / p) (i₀ + t) (by omega)]

/-- **Morse and Hedlund's factor-complexity theorem (Morse–Hedlund 1940):** an infinite word
`w : ℕ → α` is eventually periodic if and only if there exist `n : ℕ` and `S : Finset (List α)`
with `S.card ≤ n` containing every length-`n` factor `wordSlice w i n`; hence every aperiodic word
has at least `n + 1` distinct factors of length `n` for every `n : ℕ`. -/
theorem morse_hedlund_eventuallyPeriodic_iff (w : ℕ → α) :
    (IsEventuallyPeriodic w ↔
      ∃ (n : ℕ) (S : Finset (List α)), S.card ≤ n ∧ ∀ i : ℕ, wordSlice w i n ∈ S) ∧
      (¬ IsEventuallyPeriodic w →
        ∀ (n : ℕ) (S : Finset (List α)), (∀ i : ℕ, wordSlice w i n ∈ S) → n + 1 ≤ S.card) := by
  let _ : DecidableEq α := Classical.decEq α
  have hiff : IsEventuallyPeriodic w ↔
      ∃ (n : ℕ) (S : Finset (List α)), S.card ≤ n ∧ ∀ i : ℕ, wordSlice w i n ∈ S := by
    constructor
    · -- Forward direction: every slice starting at `i ≥ N + p` repeats an earlier residue mod `p`.
      rintro ⟨N, p, hp, hper⟩
      exact ⟨N + p, (Finset.range (N + p)).image fun j => wordSlice w j (N + p),
        Finset.card_image_le.trans (by simp), wordSlice_mem_image_range_of_period hp hper (N + p)⟩
    · -- Reverse direction: find a complexity plateau `|F k| = |F (k + 1)|` and apply pigeonhole.
      rintro ⟨n, S, hScard, hSmem⟩
      let _ : ∀ u : List α, Decidable (∃ i : ℕ, wordSlice w i n = u) :=
        fun _ => Classical.dec _
      let S₀ := S.filter fun u => ∃ i : ℕ, wordSlice w i n = u
      let F : ℕ → Finset (List α) := fun k => S₀.image (List.take k)
      have hmem_F : ∀ {k : ℕ}, k ≤ n → ∀ u : List α, u ∈ F k ↔ ∃ i : ℕ, wordSlice w i k = u := by
        intro k hkn u
        simp only [F, S₀, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, i, rfl⟩, rfl⟩
          exact ⟨i, (wordSlice_take w i k n hkn).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨wordSlice w i n, ⟨hSmem i, i, rfl⟩, wordSlice_take w i k n hkn⟩
      have hF0 : (F 0).card = 1 := by
        have heq : F 0 = {[]} := by
          ext u
          rw [hmem_F (Nat.zero_le n), Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => by simpa [wordSlice] using h.symm,
            fun h => ⟨0, by simp [wordSlice, h]⟩⟩
        rw [heq, Finset.card_singleton]
      have hFn : (F n).card ≤ n := by
        have hsub : F n ⊆ S := by
          intro u hu
          obtain ⟨i, rfl⟩ := (hmem_F le_rfl u).mp hu
          exact hSmem i
        exact (Finset.card_le_card hsub).trans hScard
      have hF_img : ∀ k : ℕ, k < n → (F (k + 1)).image (List.take k) = F k := by
        intro k hk
        ext u
        rw [Finset.mem_image, hmem_F (by omega)]
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨i, rfl⟩ := (hmem_F (by omega) v).mp hv
          exact ⟨i, (wordSlice_take w i k (k + 1) (by omega)).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨wordSlice w i (k + 1), (hmem_F (by omega) _).mpr ⟨i, rfl⟩,
            wordSlice_take w i k (k + 1) (by omega)⟩
      have hF_mono : ∀ k : ℕ, k < n → (F k).card ≤ (F (k + 1)).card := fun k hk => by
        rw [← hF_img k hk]
        exact Finset.card_image_le
      have hex_eq : ∃ k : ℕ, k < n ∧ (F k).card = (F (k + 1)).card := by
        by_contra hlt
        push Not at hlt
        have hgrow : ∀ k : ℕ, k ≤ n → k + 1 ≤ (F k).card := by
          intro k
          induction k with
          | zero =>
            intro _
            omega
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hF_mono k (by omega)
            have h3 := hlt k (by omega)
            omega
        have := hgrow n le_rfl
        omega
      obtain ⟨k, hkn, hcard_eq⟩ := hex_eq
      -- Right-uniqueness at plateau length `k`: matching `k`-slices determine the next letter.
      have hinj : Set.InjOn (List.take k) (F (k + 1) : Set (List α)) := by
        apply Finset.injOn_of_card_image_eq
        rw [hF_img k hkn, hcard_eq]
      have hstep : ∀ i j : ℕ, wordSlice w i k = wordSlice w j k → w (i + k) = w (j + k) := by
        intro i j hij
        have h1 : wordSlice w i (k + 1) ∈ F (k + 1) := (hmem_F (by omega) _).mpr ⟨i, rfl⟩
        have h2 : wordSlice w j (k + 1) ∈ F (k + 1) := (hmem_F (by omega) _).mpr ⟨j, rfl⟩
        have htk : (wordSlice w i (k + 1)).take k = (wordSlice w j (k + 1)).take k := by
          rw [wordSlice_take w i k (k + 1) (by omega), wordSlice_take w j k (k + 1) (by omega), hij]
        have heq := hinj h1 h2 htk
        have hg := congrArg (fun l : List α => l[k]?) heq
        rw [wordSlice_getElem? w i (k + 1) k (Nat.lt_succ_self k),
          wordSlice_getElem? w j (k + 1) k (Nat.lt_succ_self k)] at hg
        exact Option.some.inj hg
      have hall_shift : ∀ i j : ℕ, wordSlice w i k = wordSlice w j k →
          ∀ t : ℕ, wordSlice w (i + t) k = wordSlice w (j + t) k ∧ w (i + t) = w (j + t) := by
        intro i j hij t
        induction t with
        | zero =>
          refine ⟨by simpa using hij, ?_⟩
          by_cases hk0 : k = 0
          · subst hk0
            simpa using hstep i j hij
          · have hg := congrArg (fun l : List α => l[0]?) hij
            rw [wordSlice_getElem? w i k 0 (Nat.pos_of_ne_zero hk0),
              wordSlice_getElem? w j k 0 (Nat.pos_of_ne_zero hk0), add_zero, add_zero] at hg
            exact Option.some.inj hg
        | succ t ih =>
          have hnext : w (i + t + k) = w (j + t + k) := hstep (i + t) (j + t) ih.left
          have hslice' : wordSlice w (i + (t + 1)) k = wordSlice w (j + (t + 1)) k := by
            refine wordSlice_ext fun r hr => ?_
            by_cases hr1 : r + 1 < k
            · have hg := congrArg (fun l : List α => l[r + 1]?) ih.left
              rw [wordSlice_getElem? w (i + t) k (r + 1) hr1,
                wordSlice_getElem? w (j + t) k (r + 1) hr1] at hg
              have hval := Option.some.inj hg
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hval
            · have hr_eq : r + 1 = k := by omega
              have hi_eq : i + (t + 1) + r = i + t + k := by omega
              have hj_eq : j + (t + 1) + r = j + t + k := by omega
              rwa [hi_eq, hj_eq]
          refine ⟨hslice', ?_⟩
          by_cases hk0 : k = 0
          · subst hk0
            simpa using hstep (i + (t + 1)) (j + (t + 1)) hslice'
          · have hg := congrArg (fun l : List α => l[0]?) hslice'
            rw [wordSlice_getElem? w (i + (t + 1)) k 0 (Nat.pos_of_ne_zero hk0),
              wordSlice_getElem? w (j + (t + 1)) k 0 (Nat.pos_of_ne_zero hk0),
              add_zero, add_zero] at hg
            exact Option.some.inj hg
      -- Pigeonhole on `Fin ((F k).card + 1) → F k` produces two equal `k`-slices.
      let f : Fin ((F k).card + 1) → F k :=
        fun x => ⟨wordSlice w x.val k, (hmem_F (by omega) _).mpr ⟨x.val, rfl⟩⟩
      have hcard_lt : Fintype.card (F k) < Fintype.card (Fin ((F k).card + 1)) := by
        rw [Fintype.card_coe, Fintype.card_fin]
        omega
      obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      have hval_ne : x.val ≠ y.val := fun h => hne (Fin.ext h)
      have hfeq : wordSlice w x.val k = wordSlice w y.val k := congrArg Subtype.val hxy
      have hfrom_lt : ∀ a b : ℕ, a < b → wordSlice w a k = wordSlice w b k →
          IsEventuallyPeriodic w := fun a b hab hEq =>
        ⟨a, b - a, by omega, fun m hm => by
          have h1 := (hall_shift a b hEq (m - a)).right
          have ha_eq : a + (m - a) = m := by omega
          have hb_eq : b + (m - a) = m + (b - a) := by omega
          rw [ha_eq, hb_eq] at h1
          exact h1.symm⟩
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hfrom_lt x.val y.val hlt hfeq
      · exact hfrom_lt y.val x.val hgt hfeq.symm
  refine ⟨hiff, fun hnot n S hS => ?_⟩
  by_contra hlt
  exact hnot (hiff.mpr ⟨n, S, by omega, hS⟩)

/-- **Ultimately periodic words have bounded subword complexity**
(`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §9.1, Corollary 9.1, p. 425): an infinite word
`w : ℕ → α` is eventually periodic if and only if its subword complexity is bounded, i.e. there is
a bound `B` such that for every length `n` all length-`n` factors `wordSlice w i n` lie in a finite
set of at most `B` words. The alphabet may be arbitrary (the source assumes a finite alphabet with
at least two letters). -/
theorem isEventuallyPeriodic_iff_factorComplexity_bounded (w : ℕ → α) :
    IsEventuallyPeriodic w ↔
      ∃ B : ℕ, ∀ n : ℕ, ∃ S : Finset (List α), S.card ≤ B ∧ ∀ i : ℕ, wordSlice w i n ∈ S := by
  classical
  constructor
  · rintro ⟨N, p, hp, hper⟩
    exact ⟨N + p, fun n => ⟨(Finset.range (N + p)).image fun j => wordSlice w j n,
      Finset.card_image_le.trans (by simp), wordSlice_mem_image_range_of_period hp hper n⟩⟩
  · rintro ⟨B, hB⟩
    obtain ⟨S, hS, hmem⟩ := hB B
    exact (morse_hedlund_eventuallyPeriodic_iff w).1.mpr ⟨B, S, hS, hmem⟩

/-- **Unbounded subword complexity is at least `n + 1`** (`[ChoffrutKarhumaki1997]`, Vol. 1,
Chapter 6, §9.1, Theorem 9.1, p. 425): if the subword complexity of an infinite word `w : ℕ → α`
is not bounded, then for every length `n` every finite set containing all length-`n` factors of
`w` has at least `n + 1` elements. This holds for every `n` (the source states `n ≥ 1`) and over
an arbitrary alphabet (the source assumes a finite alphabet with at least two letters). -/
theorem succ_le_card_of_factorComplexity_unbounded {w : ℕ → α}
    (hw : ¬ ∃ B : ℕ, ∀ n : ℕ,
      ∃ S : Finset (List α), S.card ≤ B ∧ ∀ i : ℕ, wordSlice w i n ∈ S)
    (n : ℕ) (S : Finset (List α)) (hS : ∀ i : ℕ, wordSlice w i n ∈ S) : n + 1 ≤ S.card :=
  (morse_hedlund_eventuallyPeriodic_iff w).2
    (fun h => hw ((isEventuallyPeriodic_iff_factorComplexity_bounded w).mp h)) n S hS

/-- Every eventually periodic word contains a nonempty `k`-th power `wordPow u k` for any `k`. -/
theorem isInfWordFactor_wordPow_of_isEventuallyPeriodic {w : ℕ → α}
    (hw : IsEventuallyPeriodic w) (k : ℕ) :
    ∃ u : List α, u ≠ [] ∧ IsInfWordFactor w (wordPow u k) := by
  rcases hw with ⟨N, p, hp, hper⟩
  set u := wordSlice w N p
  have hu_len : u.length = p := wordSlice_length w N p
  have hu_pos : 0 < u.length := by omega
  have hu_ne : u ≠ [] := fun h => by
    have := congrArg List.length h
    rw [hu_len, List.length_nil] at this
    omega
  refine ⟨u, hu_ne, N, ?_⟩
  refine List.ext_getElem (by simp only [wordSlice_length]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₁
  rw [wordSlice_getElem w N _ j hj₁, wordPow_getElem hu_pos k j hj₂]
  have hj_mod : j % u.length < p := by
    rw [hu_len]
    exact Nat.mod_lt j (by omega)
  have hj_div : N + j = (N + j % u.length) + (j / u.length) * p := by
    have hdiv := Nat.div_add_mod j p
    rw [Nat.mul_comm] at hdiv
    rw [hu_len]
    omega
  rw [hj_div, isEventuallyPeriodic_shift_mul hper (j / u.length) (N + j % u.length) (by omega)]
  exact (wordSlice_getElem w N p (j % u.length) hj_mod).symm

end MorseHedlund

end Cslib.Combinatorics.Words
