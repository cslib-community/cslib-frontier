/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FibonacciWord
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.MorseHedlund
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix

/-!
# Fibonacci Palindrome Counts, Aperiodicity, and Strict `1`-Balance

Strictly zero-`Real`, zero-`Complex`, and completely computable proofs of X. Droubay and
G. Pirillo's (1999) exact palindrome-count theorem for `fibWord`, aperiodicity of `fibWord`,
`thueMorse`, and `thueTernary`, and strict `1`-balance of `fibFactors n`.

## Main results

* `Cslib.Combinatorics.Words.fibFactors_palindrome_card`: `fibFactors n` contains `1` palindrome
  when `n` is even and `2` palindromes when `n` is odd.
* `Cslib.Combinatorics.Words.fibWord_not_eventuallyPeriodic_and_balanced`: `fibWord`, `thueMorse`,
  and `thueTernary` are not eventually periodic, and any two length-`n` factors of `fibWord` differ
  in their `true`-counts (and `false`-counts) by at most `1`.

## Implementation notes

* The shared infix-closure lemma `fibFactors_infix_mem` is factored once and reused across
  palindrome extension (`fibFactors_pal_ext_unique`), the palindrome bijection
  (`fibFactors_palindrome_card`), and minimal-counterexample balance descent
  (`fibWord_not_eventuallyPeriodic_and_balanced`).
* `fibFactors_palindrome_card` establishes `|Pal(n + 2)| = |Pal(n)|` by a bijection stripping the
  outer matching letters (`u ↦ u.tail.dropLast`), relying on `fibFactors_pal_ext_unique` for both
  injectivity and surjectivity.

## References

* M. Morse, G. A. Hedlund, *Symbolic dynamics II: Sturmian trajectories*, *Amer. J. Math.* 62
  (1940)
* X. Droubay, G. Pirillo, *Palindromes and Sturmian words*, *Theoret. Comput. Sci.* 223 (1999)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

/-- Every contiguous subfactor of a Fibonacci factor is again a Fibonacci factor. -/
private theorem fibFactors_infix_mem {n m : ℕ} {x y : List Bool} (hx : x ∈ fibFactors n)
    (hy : y <:+: x) (hylen : y.length = m) : y ∈ fibFactors m := by
  obtain ⟨i, rfl⟩ := (fibFactors_mem_and_card n).1 x |>.mp hx
  rcases hy with ⟨s, t, hst⟩
  refine ((fibFactors_mem_and_card m).1 y).mpr ⟨i + s.length, ?_⟩
  refine List.ext_getElem (by rw [wordSlice_length, hylen]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₁
  rw [wordSlice_getElem fibWord (i + s.length) m j hj₁]
  have hlt : s.length + j < n := by
    have := congrArg List.length hst
    simp only [List.length_append, wordSlice_length, hylen] at this
    omega
  have hget := wordSlice_eq_getElem_of_eq hst.symm hlt (by rw [hst, wordSlice_length]; exact hlt)
  rw [Nat.add_assoc, hget]
  have hge : s.length ≤ s.length + j := Nat.le_add_right _ _
  have hsub : s.length + j - s.length = j := Nat.add_sub_cancel_left _ _
  simp only [List.append_assoc, List.getElem_append_right hge, hsub, List.getElem_append_left hj₂]

/-- Every nonempty palindrome of length `m + 2` decomposes as `[b] ++ u.tail.dropLast ++ [b]`
whose center `u.tail.dropLast` is also a palindrome. -/
private theorem palindrome_decomp_succ_succ {m : ℕ} {u : List Bool} (hlen : u.length = m + 2)
    (hpal : u.reverse = u) :
    (∃ b : Bool, u = [b] ++ u.tail.dropLast ++ [b]) ∧
      u.tail.dropLast.reverse = u.tail.dropLast := by
  cases u with
  | nil => simp at hlen
  | cons a t =>
    have ht_ne : t ≠ [] := fun h => by simp [h] at hlen
    have hdl := List.dropLast_append_getLast ht_ne
    have ha_eq : t.getLast ht_ne = a := by
      have h1 := congrArg List.head? hpal
      have hrev : (a :: t).reverse = t.getLast ht_ne :: (t.dropLast.reverse ++ [a]) := by
        conv_lhs => rw [← hdl]
        simp [List.reverse_append]
      rw [hrev] at h1
      simpa using h1
    have hsplit : a :: t = [a] ++ t.dropLast ++ [a] := by
      rw [← ha_eq]
      simpa using congrArg (a :: ·) hdl.symm
    refine ⟨⟨a, hsplit⟩, ?_⟩
    have hrev := congrArg List.reverse hsplit
    rw [hpal] at hrev
    have hEq : [a] ++ t.dropLast ++ [a] = ([a] ++ t.dropLast ++ [a]).reverse :=
      hsplit.symm.trans hrev
    simp only [List.reverse_append, List.singleton_append, List.reverse_cons] at hEq
    exact (List.append_cancel_right (List.cons.inj hEq).right).symm

/-- Every factor `p ∈ fibFactors n` occurs at a positive index `j ≥ 1`, and hence admits both a
left and right neighbor `[a] ++ p ++ [b] ∈ fibFactors (n + 2)`. -/
private theorem fibFactors_exists_two_sided_ext {n : ℕ} {p : List Bool} (hp : p ∈ fibFactors n) :
    ∃ a b : Bool, [a] ++ p ++ [b] ∈ fibFactors (n + 2) := by
  have hp_len : p.length = n := fibFactors_length hp
  obtain ⟨i, hi⟩ := ((fibFactors_mem_and_card n).1 p).mp hp
  set m := i + n + 4
  have hlen_m : i + n ≤ (fibFinite (m + 1)).length :=
    (lt_fibFinite_length_of_add_le (n := i + n) (m := m + 1) (by omega)).le
  have hF2_pos : 1 ≤ (fibFinite (m + 2)).length :=
    (lt_fibFinite_length_of_add_le (n := 1) (m := m + 2) (by omega)).le
  set j := (fibFinite (m + 2)).length + i
  have hj_slice : wordSlice fibWord j n = p := by
    rw [← hi]
    refine wordSlice_ext fun t ht => ?_
    have hlt1 : i + t < (fibFinite (m + 1)).length := by omega
    have hlt2 : j + t < (fibFinite (m + 3)).length := by
      change (fibFinite (m + 2)).length + i + t <
        (fibFinite (m + 2) ++ fibFinite (m + 1)).length
      rw [List.length_append]
      omega
    rw [fibWord_eq_fibFinite_getElem (m := m + 3) (by omega) hlt2,
      fibWord_eq_fibFinite_getElem (m := m + 1) (by omega) hlt1]
    have hlt2' : j + t < (fibFinite (m + 2) ++ fibFinite (m + 1)).length := hlt2
    have hstep : (fibFinite (m + 3))[j + t]'hlt2 =
        (fibFinite (m + 2) ++ fibFinite (m + 1))[j + t]'hlt2' := rfl
    rw [hstep, List.getElem_append_right (by omega)]
    congr 1
    omega
  refine ⟨fibWord (j - 1), fibWord (j + n), ((fibFactors_mem_and_card (n + 2)).1 _).mpr
    ⟨j - 1, ?_⟩⟩
  refine List.ext_getElem (by simp [wordSlice_length, hp_len]) fun t ht₁ _ => ?_
  rw [wordSlice_length] at ht₁
  rw [wordSlice_getElem fibWord (j - 1) (n + 2) t ht₁]
  cases t with
  | zero => simp
  | succ t' =>
    by_cases ht' : t' < n
    · have h1 : ([fibWord (j - 1)] ++ p ++ [fibWord (j + n)])[t' + 1] = p[t']'(by omega) := by
        have hlt_a : t' + 1 < ([fibWord (j - 1)] ++ p).length := by
          simp only [List.length_append, List.length_singleton, hp_len]
          omega
        rw [List.getElem_append_left hlt_a,
          List.getElem_append_right (by simp : ([fibWord (j - 1)]).length ≤ t' + 1)]
        simp only [List.length_singleton, Nat.add_sub_cancel]
      rw [h1]
      have h2 := wordSlice_eq_getElem_of_eq hj_slice ht' (by omega)
      have hidx : j - 1 + (t' + 1) = j + t' := by omega
      rw [hidx]
      exact h2
    · have hteq : t' = n := by omega
      subst t'
      have h1 : ([fibWord (j - 1)] ++ p ++ [fibWord (j + n)])[n + 1] = fibWord (j + n) := by
        have hle_a : ([fibWord (j - 1)] ++ p).length ≤ n + 1 := by simp [hp_len]
        have hlen_a : ([fibWord (j - 1)] ++ p).length = n + 1 := by simp [hp_len]
        rw [List.getElem_append_right hle_a]
        simp only [hlen_a, Nat.sub_self, List.getElem_cons_zero]
      have hidx : j - 1 + (n + 1) = j + n := by omega
      rw [h1, hidx]

/-- Every palindrome `p ∈ fibFactors n` admits a unique symmetric extension
`[b] ++ p ++ [b] ∈ fibFactors (n + 2)`. -/
private theorem fibFactors_pal_ext_unique {n : ℕ} {p : List Bool} (hp : p ∈ fibFactors n)
    (hpal : p.reverse = p) :
    ∃! b : Bool, [b] ++ p ++ [b] ∈ fibFactors (n + 2) := by
  have hp_len : p.length = n := fibFactors_length hp
  -- Use reversal invariance and right-special uniqueness to pin down the unique `b`.
  have hrev_ext : ∀ a b : Bool, [a] ++ p ++ [b] ∈ fibFactors (n + 2) ↔
      [b] ++ p ++ [a] ∈ fibFactors (n + 2) := fun a b => by
    have hrev : ([a] ++ p ++ [b]).reverse = [b] ++ p ++ [a] := by
      simp [List.reverse_append, hpal]
    exact ⟨fun h => hrev ▸ (fibFactors_mem_and_card (n + 2)).2.1 _ h, fun h => by
      have h' := (fibFactors_mem_and_card (n + 2)).2.1 _ h
      rwa [List.reverse_append, List.reverse_append, hpal, List.reverse_singleton,
        List.reverse_singleton, ← List.append_assoc] at h'⟩
  have hdrop_right : ∀ a b : Bool, [a] ++ p ++ [b] ∈ fibFactors (n + 2) →
      p ++ [b] ∈ fibFactors (n + 1) := fun a b hab =>
    fibFactors_infix_mem hab ⟨[a], [], by simp⟩ (by simp [hp_len])
  by_cases hrs : p = (wordSlice fibWord 0 n).reverse
  · -- Case `p = s_n`: right-special, with unique left-special extension at `b₀ = fibWord n`.
    have hleft_spec : ∀ b : Bool,
        ([false] ++ p ++ [b] ∈ fibFactors (n + 2) ∧ [true] ++ p ++ [b] ∈ fibFactors (n + 2)) ↔
          b = fibWord n := by
      intro b
      have hmem_pb : p ++ [b] ∈ fibFactors (n + 1) := by
        have h := ((fibFactors_mem_and_card n).2.2.1 p hp).mpr hrs
        cases b with
        | false => exact h.left
        | true => exact h.right
      have hmem_rev : [b] ++ p ∈ fibFactors (n + 1) := by
        have h := (fibFactors_mem_and_card (n + 1)).2.1 _ hmem_pb
        simpa [List.reverse_append, hpal] using h
      have hiff_b : ([false] ++ p ++ [b] ∈ fibFactors (n + 2) ∧
          [true] ++ p ++ [b] ∈ fibFactors (n + 2)) ↔
          ([b] ++ p) ++ [false] ∈ fibFactors (n + 2) ∧
            ([b] ++ p) ++ [true] ∈ fibFactors (n + 2) := by
        constructor
        · rintro ⟨h0, h1⟩
          exact ⟨(hrev_ext false b).mp h0, (hrev_ext true b).mp h1⟩
        · rintro ⟨h0, h1⟩
          exact ⟨(hrev_ext false b).mpr h0, (hrev_ext true b).mpr h1⟩
      rw [hiff_b, (fibFactors_mem_and_card (n + 1)).2.2.1 ([b] ++ p) hmem_rev]
      have hs1 : (wordSlice fibWord 0 (n + 1)).reverse =
          [fibWord n] ++ (wordSlice fibWord 0 n).reverse := by
        rw [wordSlice_succ, zero_add, List.reverse_append]
        simp
      rw [hs1, ← hrs]
      simp
    set b₀ := fibWord n
    have hboth := (hleft_spec b₀).mpr rfl
    have hdiag_b0 : [b₀] ++ p ++ [b₀] ∈ fibFactors (n + 2) := by
      cases hb0 : b₀ with
      | false =>
        rw [hb0] at hboth
        exact hboth.left
      | true =>
        rw [hb0] at hboth
        exact hboth.right
    have hoff : [b₀] ++ p ++ [!b₀] ∈ fibFactors (n + 2) := by
      rw [hrev_ext]
      cases hb0 : b₀ with
      | false =>
        rw [hb0] at hboth
        exact hboth.right
      | true =>
        rw [hb0] at hboth
        exact hboth.left
    have hnot_other : ¬ ([!b₀] ++ p ++ [!b₀] ∈ fibFactors (n + 2)) := by
      intro hbad
      have hne : (!b₀) = b₀ := (hleft_spec (!b₀)).mp (by
        cases hb0 : b₀ with
        | false =>
          rw [hb0] at hoff hbad
          exact ⟨hoff, hbad⟩
        | true =>
          rw [hb0] at hoff hbad
          exact ⟨hbad, hoff⟩)
      cases hb0 : b₀ <;> rw [hb0] at hne <;> exact Bool.noConfusion hne
    refine ⟨b₀, hdiag_b0, fun b hb => ?_⟩
    by_contra hne
    have hb_eq : b = !b₀ := by
      cases b <;> cases hb0 : b₀ <;> first | exact absurd hb0.symm hne | rfl
    exact hnot_other (hb_eq ▸ hb)
  · -- Case `p ≠ s_n`: `p` has a unique right-extension `b₀`, forcing `E(p) = {(b₀, b₀)}`.
    obtain ⟨a₀, b₀, hab₀⟩ := fibFactors_exists_two_sided_ext hp
    have hpb₀ : p ++ [b₀] ∈ fibFactors (n + 1) := hdrop_right a₀ b₀ hab₀
    have hnot_other : ¬ (p ++ [!b₀] ∈ fibFactors (n + 1)) := by
      intro hbad
      have hpair : p ++ [false] ∈ fibFactors (n + 1) ∧ p ++ [true] ∈ fibFactors (n + 1) := by
        cases b₀ with
        | false => exact ⟨hpb₀, hbad⟩
        | true => exact ⟨hbad, hpb₀⟩
      exact hrs (((fibFactors_mem_and_card n).2.2.1 p hp).mp hpair)
    have ha_eq : a₀ = b₀ := by
      by_contra hne
      have ha_not : a₀ = !b₀ := by
        cases a₀ <;> cases b₀ <;> first | exact absurd rfl hne | rfl
      have h1 := hdrop_right b₀ a₀ ((hrev_ext a₀ b₀).mp hab₀)
      rw [ha_not] at h1
      exact hnot_other h1
    subst a₀
    refine ⟨b₀, hab₀, fun b hb => ?_⟩
    by_contra hne
    have hb_not : b = !b₀ := by
      cases b <;> cases b₀ <;> first | exact absurd rfl hne | rfl
    rw [hb_not] at hb
    exact hnot_other (hdrop_right (!b₀) (!b₀) hb)

/-- **Droubay–Pirillo palindrome theorem for the Fibonacci word (Droubay–Pirillo 1999):** for every
`n : ℕ` (including `n = 0`, where `[]` is the unique palindrome), `fibFactors n` contains `1`
palindrome when `n` is even and `2` palindromes when `n` is odd. -/
theorem fibFactors_palindrome_card (n : ℕ) :
    ((fibFactors n).filter fun u => u.reverse = u).card = if n % 2 = 0 then 1 else 2 := by
  have hstep : ∀ m : ℕ,
      ((fibFactors (m + 2)).filter fun u => u.reverse = u).card =
        ((fibFactors m).filter fun u => u.reverse = u).card := by
    intro m
    refine Finset.card_bij (fun u _ => u.tail.dropLast) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_pal⟩
      have hu_len : u.length = m + 2 := fibFactors_length hu_mem
      obtain ⟨⟨b, hsplit⟩, hmid_pal⟩ := palindrome_decomp_succ_succ hu_len hu_pal
      have hmid_mem : u.tail.dropLast ∈ fibFactors m :=
        fibFactors_infix_mem hu_mem ⟨[b], [b], hsplit.symm⟩ (by simp [hu_len])
      exact Finset.mem_filter.mpr ⟨hmid_mem, hmid_pal⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rcases Finset.mem_filter.mp hu₁ with ⟨hu1_mem, hu1_pal⟩
      rcases Finset.mem_filter.mp hu₂ with ⟨hu2_mem, hu2_pal⟩
      obtain ⟨⟨b₁, hb₁⟩, hp_pal⟩ :=
        palindrome_decomp_succ_succ (fibFactors_length hu1_mem) hu1_pal
      obtain ⟨⟨b₂, hb₂⟩, _⟩ :=
        palindrome_decomp_succ_succ (fibFactors_length hu2_mem) hu2_pal
      let p := u₁.tail.dropLast
      have hb1_p : u₁ = [b₁] ++ p ++ [b₁] := hb₁
      have hb2_p : u₂ = [b₂] ++ p ++ [b₂] := by rwa [← heq] at hb₂
      have hp_mem : p ∈ fibFactors m :=
        fibFactors_infix_mem hu1_mem ⟨[b₁], [b₁], hb1_p.symm⟩
          (by simp [p, fibFactors_length hu1_mem])
      obtain ⟨b₀, _, huniq⟩ := fibFactors_pal_ext_unique hp_mem hp_pal
      have hb1_mem : [b₁] ++ p ++ [b₁] ∈ fibFactors (m + 2) := hb1_p ▸ hu1_mem
      have hb2_mem : [b₂] ++ p ++ [b₂] ∈ fibFactors (m + 2) := hb2_p ▸ hu2_mem
      have hb1_eq : b₁ = b₀ := huniq b₁ hb1_mem
      have hb2_eq : b₂ = b₀ := huniq b₂ hb2_mem
      rw [hb1_p, hb2_p, hb1_eq, hb2_eq]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_pal⟩
      obtain ⟨b, hb_mem, _⟩ := fibFactors_pal_ext_unique hp_mem hp_pal
      refine ⟨[b] ++ p ++ [b], Finset.mem_filter.mpr ⟨hb_mem, ?_⟩, ?_⟩
      · simp [List.reverse_append, hp_pal]
      · simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have h0 : (fibFactors 0).filter (fun u => u.reverse = u) = {[]} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton, (fibFactors_mem_and_card 0).1]
        exact ⟨fun ⟨⟨_, h⟩, _⟩ => by simpa [wordSlice] using h.symm,
          fun h => ⟨⟨0, by simp [wordSlice, h]⟩, by simp [h]⟩⟩
      rw [h0]
      decide
    | 1 =>
      have h1 : (fibFactors 1).filter (fun u => u.reverse = u) = {[false], [true]} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, _⟩
          have hlen := fibFactors_length hu
          match u with
          | [b] => cases b <;> simp
          | [] | _ :: _ :: _ => simp at hlen
        · rintro (rfl | rfl)
          · exact ⟨((fibFactors_mem_and_card 1).1 _).mpr ⟨0, by decide⟩, rfl⟩
          · exact ⟨((fibFactors_mem_and_card 1).1 _).mpr ⟨1, by decide⟩, rfl⟩
      rw [h1]
      decide
    | m + 2 =>
      rw [hstep m, ih m (by omega)]
      simp

/-- Strict `1`-balance of `fibFactors n` for `true`-counts, proved by minimal-length
counterexample descent. -/
private theorem fibFactors_balanced_true (n : ℕ) {u v : List Bool}
    (hu : u ∈ fibFactors n) (hv : v ∈ fibFactors n) :
    u.count true ≤ v.count true + 1 := by
  by_contra hbad_single
  have hbad : ∃ m : ℕ, ∃ u v : List Bool,
      u ∈ fibFactors m ∧ v ∈ fibFactors m ∧ v.count true + 2 ≤ u.count true :=
    ⟨n, u, v, hu, hv, by omega⟩
  classical
  set n₀ := Nat.find hbad
  have hn₀ : ∃ u v : List Bool,
      u ∈ fibFactors n₀ ∧ v ∈ fibFactors n₀ ∧ v.count true + 2 ≤ u.count true :=
    Nat.find_spec hbad
  have hmin : ∀ m < n₀, ¬ ∃ u v : List Bool,
      u ∈ fibFactors m ∧ v ∈ fibFactors m ∧ v.count true + 2 ≤ u.count true :=
    fun m hm => Nat.find_min hbad hm
  rcases hn₀ with ⟨u, v, hu, hv, hcnt⟩
  have hulen : u.length = n₀ := fibFactors_length hu
  have hvlen : v.length = n₀ := fibFactors_length hv
  have hge2 : 2 ≤ n₀ :=
    Nat.le_trans (by omega) (hulen ▸ List.count_le_length (a := true) (l := u))
  -- Phase 1: Minimality forces `u = true :: p ++ [true]` and `v = false :: q ++ [false]`.
  cases u with
  | nil =>
    simp at hulen
    omega
  | cons ua u' =>
    cases v with
    | nil =>
      simp at hvlen
      omega
    | cons va v' =>
      have hhead : ua = true ∧ va = false := by
        by_contra hne
        have h1 : u'.count true ≥ v'.count true + 2 := by
          simp only [List.count_cons] at hcnt
          cases ua <;> cases va <;> simp at hcnt hne ⊢ <;> omega
        exact hmin (n₀ - 1) (by omega) ⟨u', v',
          fibFactors_infix_mem hu (List.suffix_cons ua u').isInfix (by simp at hulen; omega),
          fibFactors_infix_mem hv (List.suffix_cons va v').isInfix (by simp at hvlen; omega), h1⟩
      rcases hhead with ⟨rfl, rfl⟩
      have hu'_ne : u' ≠ [] := fun h => by
        simp [h] at hulen
        omega
      have hv'_ne : v' ≠ [] := fun h => by
        simp [h] at hvlen
        omega
      set p := u'.dropLast
      set q := v'.dropLast
      set ub := u'.getLast hu'_ne
      set vb := v'.getLast hv'_ne
      have hu'_eq : u' = p ++ [ub] := (List.dropLast_append_getLast hu'_ne).symm
      have hv'_eq : v' = q ++ [vb] := (List.dropLast_append_getLast hv'_ne).symm
      have hlast : ub = true ∧ vb = false := by
        by_contra hne
        have h1 : (true :: p).count true ≥ (false :: q).count true + 2 := by
          rw [hu'_eq, hv'_eq] at hcnt
          simp only [List.count_cons, List.count_append, List.count_nil] at hcnt ⊢
          cases hub : ub <;> cases hvb : vb <;> rw [hub, hvb] at hcnt hne <;>
            simp at hcnt hne ⊢ <;> omega
        exact hmin (n₀ - 1) (by omega) ⟨true :: p, false :: q,
          fibFactors_infix_mem hu ⟨[], [ub], by simp [hu'_eq]⟩
            (by simp [p]; simp at hulen; omega),
          fibFactors_infix_mem hv ⟨[], [vb], by simp [hv'_eq]⟩
            (by simp [q]; simp at hvlen; omega), h1⟩
      rcases hlast with ⟨hub, hvb⟩
      rw [hub] at hu'_eq
      rw [hvb] at hv'_eq
      have hp_len : p.length = n₀ - 2 := by
        simp only [p, List.length_dropLast]
        simp only [List.length_cons] at hulen
        omega
      have hq_len : q.length = n₀ - 2 := by
        simp only [q, List.length_dropLast]
        simp only [List.length_cons] at hvlen
        omega
      have hcnt_pq : q.count true ≤ p.count true := by
        rw [hu'_eq, hv'_eq] at hcnt
        simp only [List.count_cons, List.count_append, List.count_nil,
          beq_self_eq_true, ↓reduceIte] at hcnt
        omega
      -- Phase 2: Case split on `p = q` (contradicting palindrome extension) vs first mismatch.
      by_cases hpq : p = q
      · rw [← hpq] at hv'_eq
        have hp_mem : p ∈ fibFactors (n₀ - 2) :=
          fibFactors_infix_mem hu ⟨[true], [true], by simp [hu'_eq]⟩ hp_len
        have hpt : p ++ [true] ∈ fibFactors (n₀ - 2 + 1) :=
          fibFactors_infix_mem hu ⟨[true], [], by simp [hu'_eq]⟩ (by simp [hp_len])
        have hpf : p ++ [false] ∈ fibFactors (n₀ - 2 + 1) :=
          fibFactors_infix_mem hv ⟨[false], [], by simp [hv'_eq]⟩ (by simp [hp_len])
        have hp_eq := ((fibFactors_mem_and_card (n₀ - 2)).2.2.1 p hp_mem).mp ⟨hpf, hpt⟩
        have htp : [true] ++ p ∈ fibFactors (n₀ - 2 + 1) :=
          fibFactors_infix_mem hu ⟨[], [true], by simp [hu'_eq]⟩ (by simp [hp_len])
        have hfp : [false] ++ p ∈ fibFactors (n₀ - 2 + 1) :=
          fibFactors_infix_mem hv ⟨[], [false], by simp [hv'_eq]⟩ (by simp [hp_len])
        have hrev_t : p.reverse ++ [true] ∈ fibFactors (n₀ - 2 + 1) := by
          simpa [List.reverse_append] using (fibFactors_mem_and_card (n₀ - 2 + 1)).2.1 _ htp
        have hrev_f : p.reverse ++ [false] ∈ fibFactors (n₀ - 2 + 1) := by
          simpa [List.reverse_append] using (fibFactors_mem_and_card (n₀ - 2 + 1)).2.1 _ hfp
        have hprev_eq := ((fibFactors_mem_and_card (n₀ - 2)).2.2.1 p.reverse
          ((fibFactors_mem_and_card (n₀ - 2)).2.1 _ hp_mem)).mp ⟨hrev_f, hrev_t⟩
        have hpal : p.reverse = p := hprev_eq.trans hp_eq.symm
        obtain ⟨b₀, _, huniq⟩ := fibFactors_pal_ext_unique hp_mem hpal
        have htrue_mem : [true] ++ p ++ [true] ∈ fibFactors (n₀ - 2 + 2) := by
          have : n₀ - 2 + 2 = n₀ := by omega
          rw [this]
          simpa [hu'_eq] using hu
        have hfalse_mem : [false] ++ p ++ [false] ∈ fibFactors (n₀ - 2 + 2) := by
          have : n₀ - 2 + 2 = n₀ := by omega
          rw [this]
          simpa [hv'_eq] using hv
        have h1 := huniq true htrue_mem
        have h2 := huniq false hfalse_mem
        exact Bool.noConfusion (h1.trans h2.symm)
      · have hex_mis : ∃ j : ℕ, ∃ hj : j < n₀ - 2,
            p[j]'(hp_len.symm ▸ hj) ≠ q[j]'(hq_len.symm ▸ hj) := by
          by_contra hall
          push Not at hall
          exact hpq (List.ext_getElem (hp_len.trans hq_len.symm) fun j hj₁ _ =>
            hall j (hp_len ▸ hj₁))
        let _ : DecidablePred
            (fun j : ℕ => ∃ hj : j < n₀ - 2,
              p[j]'(hp_len.symm ▸ hj) ≠ q[j]'(hq_len.symm ▸ hj)) :=
          fun _ => Classical.dec _
        let j := Nat.find hex_mis
        rcases Nat.find_spec hex_mis with ⟨hj_lt, hmis⟩
        have hpref_eq : p.take j = q.take j := by
          refine List.ext_getElem (by simp [hp_len, hq_len]) fun t ht₁ _ => ?_
          have ht_lt : t < j := by
            simp [hp_len] at ht₁
            omega
          have hnot := Nat.find_min hex_mis ht_lt
          push Not at hnot
          simpa using hnot (by omega)
        set r := p.take j
        set p' := p.drop (j + 1)
        set q' := q.drop (j + 1)
        set a := p[j]'(by omega)
        set b := q[j]'(by omega)
        have hp_sp : p = r ++ [a] ++ p' := by
          have h1 : p = p.take j ++ p.drop j := (List.take_append_drop j p).symm
          have h2 : p.drop j = a :: p' := List.drop_eq_getElem_cons (by omega)
          rw [h1, h2]
          simp [r]
        have hq_sp : q = r ++ [b] ++ q' := by
          have h1 : q = q.take j ++ q.drop j := (List.take_append_drop j q).symm
          have h2 : q.drop j = b :: q' := List.drop_eq_getElem_cons (by omega)
          rw [h1, h2, ← hpref_eq]
          simp [r]
        have hmis_ab : a ≠ b := hmis
        cases ha : a with
        | true =>
          have hb : b = false := by
            cases hb' : b with
            | false => rfl
            | true => exact absurd (ha.trans hb'.symm) hmis_ab
          have hr_len : r.length = j := by
            simp [r, hp_len]
            omega
          refine hmin (j + 2) (by omega) ⟨[true] ++ r ++ [true], [false] ++ r ++ [false],
            fibFactors_infix_mem hu ⟨[], p' ++ [true],
              by simp [hu'_eq, hp_sp, ha, List.append_assoc]⟩ (by simp [hr_len]),
            fibFactors_infix_mem hv ⟨[], q' ++ [false],
              by simp [hv'_eq, hq_sp, hb, List.append_assoc]⟩ (by simp [hr_len]), ?_⟩
          simp [List.count_append]
        | false =>
          have hb : b = true := by
            cases hb' : b with
            | true => rfl
            | false => exact absurd (ha.trans hb'.symm) hmis_ab
          have hp'_len : p'.length = n₀ - 2 - (j + 1) := by simp [p', hp_len]
          have hq'_len : q'.length = n₀ - 2 - (j + 1) := by simp [q', hq_len]
          have hcnt' : q'.count true + 1 ≤ p'.count true := by
            rw [hp_sp, hq_sp, ha, hb] at hcnt_pq
            simp [List.count_append] at hcnt_pq
            omega
          refine hmin (n₀ - 2 - j) (by omega) ⟨p' ++ [true], q' ++ [false],
            fibFactors_infix_mem hu ⟨[true] ++ r ++ [false], [],
              by simp [hu'_eq, hp_sp, ha, List.append_assoc]⟩ (by simp [hp'_len]; omega),
            fibFactors_infix_mem hv ⟨[false] ++ r ++ [true], [],
              by simp [hv'_eq, hq_sp, hb, List.append_assoc]⟩ (by simp [hq'_len]; omega), ?_⟩
          simp [List.count_append]
          omega

/-- **Aperiodicity and strict `1`-balance of `fibWord` (Morse–Hedlund 1940):** `fibWord` is not
eventually periodic (and so are `thueMorse` and `thueTernary`), and any two length-`n` factors of
`fibWord` differ in their `true`-counts (and `false`-counts) by at most `1`. -/
theorem fibWord_not_eventuallyPeriodic_and_balanced :
    ¬ IsEventuallyPeriodic fibWord ∧
      ¬ IsEventuallyPeriodic thueMorse ∧
      ¬ IsEventuallyPeriodic thueTernary ∧
      ∀ (n : ℕ) {u v : List Bool}, u ∈ fibFactors n → v ∈ fibFactors n →
        u.count true ≤ v.count true + 1 ∧ u.count false ≤ v.count false + 1 := by
  have hfib_aper : ¬ IsEventuallyPeriodic fibWord := by
    intro hper
    obtain ⟨n, S, hScard, hSmem⟩ := (morse_hedlund_eventuallyPeriodic_iff fibWord).left.mp hper
    have hsub : fibFactors n ⊆ S := by
      intro u hu
      obtain ⟨i, rfl⟩ := ((fibFactors_mem_and_card n).1 u).mp hu
      exact hSmem i
    have hcard := (fibFactors_mem_and_card n).right.right.right
    have hle := Finset.card_le_card hsub
    omega
  have htm_aper : ¬ IsEventuallyPeriodic thueMorse := fun hper => by
    obtain ⟨u, hune, hfac⟩ := isInfWordFactor_wordPow_of_isEventuallyPeriodic hper 3
    have hcube : wordPow u 3 = u ++ u ++ u := by simp [wordPow, List.append_assoc]
    exact thueMorse_overlapFree_and_cubeFree.right u hune (hcube ▸ hfac)
  have htt_aper : ¬ IsEventuallyPeriodic thueTernary := fun hper => by
    obtain ⟨u, hune, hfac⟩ := isInfWordFactor_wordPow_of_isEventuallyPeriodic hper 2
    have hsq : wordPow u 2 = u ++ u := by simp [wordPow]
    exact thueTernary_surjective_and_squareFree.right u hune (hsq ▸ hfac)
  refine ⟨hfib_aper, htm_aper, htt_aper, fun n u v hu hv => ?_⟩
  have htrue := fibFactors_balanced_true n hu hv
  have hsum : ∀ x : List Bool, x.count true + x.count false = x.length := fun x => by
    induction x with
    | nil => rfl
    | cons b t ih => cases b <;> simp <;> omega
  have h1 := fibFactors_balanced_true n hv hu
  have hsu := hsum u
  have hsv := hsum v
  rw [fibFactors_length hu] at hsu
  rw [fibFactors_length hv] at hsv
  exact ⟨htrue, by omega⟩

end Cslib.Combinatorics.Words
